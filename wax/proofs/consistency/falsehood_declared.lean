/- Three ways the rules still let in worlds that suppose nothing and prove what is false, each of them a premise that a step of `World.Became` leaves out:
   the type of the texts may be a type without a case; the type of the quotients may be given a value later, as if it were a promise; and a function
   may be computed at once by laws that are only promised, and that are then proven by that computing.
   This is said of `World.Came` itself, so it is checked beside the drafts of the checker theorem: check_drafts.py. -/
import history
namespace Language.Kernel

/-! ### Judgements of terms whose types fit as they are written -/

variable {world : World} {hypotheses : Hypotheses}
/-- Each variable that has a type is below this number, and so is each that its type names. -/
structure Hypotheses.Below (hypotheses : Hypotheses) (next : Int) : Prop where
  above : ∀ id, next ≤ id → hypotheses id = Option.none
  types : ∀ id type, hypotheses id = some type → ∀ other ∈ type.frees, ∃ held, hypotheses other = some held
theorem Hypotheses.Below.reached {next : Int} (below : hypotheses.Below next) {term : Term} (known : ∀ other ∈ term.frees, ∃ held, hypotheses other = some held) {other : Int} (reached : Reached hypotheses term other) : ∃ held, hypotheses other = some held := by
  cases reached with
  | named is => exact known _ is
  | typed _ is among => exact below.types _ _ is _ among
theorem Hypotheses.Below.fresh {next : Int} (below : hypotheses.Below next) {domain : Term} {terms : List Term} (known : ∀ term ∈ domain :: terms, ∀ other ∈ term.frees, ∃ held, hypotheses other = some held) : Fresh hypotheses next domain terms :=
  ⟨fun term among _ reached => have is := below.reached (known term among) reached; ⟨fun same => (by obtain ⟨_, is⟩ := is; rw [below.above _ (by omega)] at is; cases is), is⟩⟩
theorem Hypotheses.Below.with {next : Int} (below : hypotheses.Below next) {type : Term} (known : ∀ other ∈ type.frees, ∃ held, hypotheses other = some held) : (hypotheses.with next type).Below (next + 1) where
  above id high := by simp only [Hypotheses.with]; rw [ite_eq_right (by omega)]; exact below.above id (by omega)
  types id held is other among := by
    have : ∃ held, hypotheses other = some held := by
      simp only [Hypotheses.with] at is; split at is
      · cases is; exact known other among
      · exact below.types _ _ is _ among
    obtain ⟨held, is⟩ := this
    simp only [Hypotheses.with]; split
    · exact ⟨_, rfl⟩
    · exact ⟨held, is⟩
theorem Hypotheses.Below.keeps {next : Int} (below : hypotheses.Below next) {type : Term} : ∀ id held, hypotheses id = some held → (hypotheses.with next type) id = some held := fun id held is => by
  simp only [Hypotheses.with]; rw [ite_eq_right (fun same => by rw [below.above id (by omega)] at is; cases is)]; exact is
/-- Each variable the term names has a type. -/
def Hypotheses.Knows (hypotheses : Hypotheses) (term : Term) : Prop := ∀ other ∈ term.frees, ∃ held, hypotheses other = some held
theorem Hypotheses.Knows.keeps {next : Int} {type term : Term} (known : hypotheses.Knows term) (below : hypotheses.Below next) : (hypotheses.with next type).Knows term := fun other among => let ⟨held, is⟩ := known other among; ⟨held, below.keeps _ _ is⟩
/-- A proposition for all of a type, and a function of it, each binder read with the next variable. -/
theorem Hypotheses.Below.pi {next : Int} (below : hypotheses.Below next) {domain body sort : Term} {level : Level} (known : hypotheses.Knows domain) (knows : hypotheses.Knows body) (typed : Typed world hypotheses domain sort) (is : Becomes world hypotheses sort (.sort level))
    (inner : Typed world (hypotheses.with next domain) (body.read next) (.sort .zero)) : Typed world hypotheses (.pi domain body) (.sort .zero) :=
  .pi typed is (below.fresh (by simpa using ⟨known, knows⟩)) inner (.here _) fun _ => rfl
theorem Hypotheses.Below.lambda {next : Int} (below : hypotheses.Below next) {domain body sort type : Term} {level : Level} (known : hypotheses.Knows domain) (knows : hypotheses.Knows body) (typed : Typed world hypotheses domain sort) (is : Becomes world hypotheses sort (.sort level))
    (inner : Typed world (hypotheses.with next domain) (body.read next) type) : Typed world hypotheses (.lambda domain body) (.pi domain (type.enclosed next false 0)) :=
  .lambda typed is (below.fresh (by simpa using ⟨known, knows⟩)) inner
theorem Hypotheses.with_here {id : Int} {type : Term} : (hypotheses.with id type) id = some type := by simp [Hypotheses.with]
theorem below_none : Hypotheses.none.Below 1 := ⟨fun _ _ => rfl, fun _ _ is => by simp [Hypotheses.none] at is⟩

/-- A function given what it asks for. -/
theorem Typed.call {function argument domain body : Term} (f : Typed world hypotheses function (.pi domain body)) (a : Typed world hypotheses argument domain) : Typed world hypotheses (.apply function argument) (body.placed [argument] 0) :=
  .apply f (.here _) (fun _ is => .named is) a (.here _)
/-- What it is given may have a type that is only equal to the one asked for. -/
theorem Typed.call_as {function argument given_ domain body : Term} (f : Typed world hypotheses function (.pi domain body)) (a : Typed world hypotheses argument given_) (same : Equal world hypotheses given_ domain) : Typed world hypotheses (.apply function argument) (body.placed [argument] 0) :=
  .apply f (.here _) (fun _ is => .named is) a same

theorem fresh_closed {key : Int} {domain : Term} {terms : List Term} (bare : ∀ term ∈ domain :: terms, term.frees = []) : Fresh hypotheses key domain terms :=
  ⟨fun term among other reached => absurd reached (unreached (bare term among))⟩
where
  unreached {term : Term} (bare : term.frees = []) {other : Int} : ¬ Reached hypotheses term other := fun reached => by
    induction reached with
    | named is => simp [bare] at is
    | typed _ _ _ ih => exact ih
theorem falsehood_typed : Typed world hypotheses falsehood (.sort .zero) :=
  .pi (key := 1) .sort (.here _) (fresh_closed (by simp [Term.frees])) (.free (by simp [Hypotheses.with]; rfl)) (.here _) fun _ => rfl
theorem knows_bare {of : Term} (bare : of.frees = []) : hypotheses.Knows of := by simp [Hypotheses.Knows, bare]
theorem knows_free {id : Int} {type : Term} (is : hypotheses id = some type) : hypotheses.Knows (.free id) := by simp [Hypotheses.Knows, Term.frees, is]
abbrev Term.prop : Term := .sort .zero
abbrev one_level : Level := .successor .zero
/-- `(it: of) -> ∀ A: Prop, A`. -/
abbrev Term.no (of : Term) : Term := .pi of falsehood

/-! ### Cantor's argument over a quotient that is `Prop → Prop` -/

namespace Cantor
/-- What the type of quotients is given as its value: `(T, r) ↦ (T → T)`. -/
def value : Term := .lambda (.sort (.parameter "u")) (.lambda (.pi (.bound 0) (.pi (.bound 1) .prop)) (.pi (.bound 1) (.bound 2)))
/-- `(T: Sort(u)) -> (r: (a: T) -> (b: T) -> Prop) -> Sort(u)`. -/
def former : Term := .pi (.sort (.parameter "u")) (.pi (.pi (.bound 0) (.pi (.bound 1) .prop)) (.sort (.parameter "u")))
/-- Any relation of propositions. -/
def relation : Term := .lambda .prop (.lambda .prop falsehood)
variable (quotient maker inducter : Int)
/-- The quotient of the propositions, and a proposition's own value in it. -/
def quotiented : Term := (Term.constant quotient [one_level]).applied [.prop, relation]
def made (of : Term) : Term := (Term.constant maker [one_level]).applied [.prop, relation, of]
/-- `of`'s value, a function of propositions, at a proposition. -/
def at_ (of argument : Term) : Term := .apply (made maker of) argument
/-- `P ↦ ¬ made(P)(P)`, which no `made(P)` is. -/
def diagonal : Term := .lambda .prop (.no (at_ maker (.bound 0) (.bound 0)))
/-- `∀ P, f(P) → ¬ made(P)(P)` and `∀ P, ¬ made(P)(P) → f(P)`, the function given as it is so many binders in. -/
def forth (f : Nat → Term) : Term := .pi .prop (.pi (.apply (f 1) (.bound 0)) (.no (at_ maker (.bound 1) (.bound 1))))
def back (f : Nat → Term) : Term := .pi .prop (.pi (.no (at_ maker (.bound 0) (.bound 0))) (.apply (f 2) (.bound 1)))
/-- f is not the diagonal. -/
def apart (f : Nat → Term) : Term := .pi (forth maker f) (.no (back maker fun more => f (more + 1)))
def motive : Term := .lambda (quotiented quotient) (apart maker .bound)
/-- No `made(a)` is the diagonal. -/
def each : Term := .lambda .prop (.lambda (forth maker fun more => made maker (.bound more)) (.lambda (back maker fun more => made maker (.bound (more + 1)))
  (.apply (slip 0) (.apply (.apply (.bound 0) (.bound 2)) (slip 0)))))
where
  /-- `λ(x: made(a)(a)). forth(a)(x)(x)` -/
  slip (more : Nat) : Term := .lambda (at_ maker (.bound (more + 2)) (.bound (more + 2))) (.apply (.apply (.apply (.bound (more + 2)) (.bound (more + 3))) (.bound 0)) (.bound 0))
/-- `λ(P: Prop). λ(x: of). x`. -/
def same (of : Term) : Term := .lambda .prop (.lambda of (.bound 0))
/-- The diagonal is not itself. -/
def proof : Term := .apply (.apply ((Term.constant inducter [one_level]).applied [.prop, relation, motive quotient maker, each maker, diagonal maker]) (same (.apply (diagonal maker) (.bound 0)))) (same (.no (at_ maker (.bound 0) (.bound 0))))

/-- `(T) -> (r) -> (a: T) -> quotient(T, r)`. -/
def making : Term := .pi (.sort (.parameter "u")) (.pi (.pi (.bound 0) (.pi (.bound 1) .prop)) (.pi (.bound 1) ((Term.constant quotient [.parameter "u"]).applied [.bound 2, .bound 1])))
/-- `(T) -> (r) -> (motive: (q: quotient(T, r)) -> Prop) -> (h: (a: T) -> motive(quotient.of(T, r, a))) -> (q: quotient(T, r)) -> motive(q)`. -/
def inducting : Term := .pi (.sort (.parameter "u")) (.pi (.pi (.bound 0) (.pi (.bound 1) .prop)) (.pi (.pi ((Term.constant quotient [.parameter "u"]).applied [.bound 1, .bound 0]) .prop)
  (.pi (.pi (.bound 2) (.apply (.bound 1) ((Term.constant maker [.parameter "u"]).applied [.bound 3, .bound 2, .bound 0]))) (.pi ((Term.constant quotient [.parameter "u"]).applied [.bound 3, .bound 2]) (.apply (.bound 2) (.bound 0))))))
/-- The world where the type of quotients has that value. -/
structure Stands (world : World) (quotient maker inducter : Int) : Prop where
  type : world.declared quotient = some ⟨["u"], former, .value value⟩
  makes : ∃ kind, world.declared maker = some ⟨["u"], making quotient, kind⟩
  inducts : ∃ kind, world.declared inducter = some ⟨["u"], inducting quotient maker, kind⟩
variable {quotient maker inducter : Int} (stands : Stands world quotient maker inducter)
include stands

/-- It goes for a function of propositions, whatever more variables are supposed. -/
def Function (world : World) (hypotheses : Hypotheses) (of : Term) : Prop := ∀ more : Hypotheses, (∀ id held, hypotheses id = some held → more id = some held) → ∃ type, Typed world more of type ∧ Becomes world more type (.pi .prop .prop)
omit stands
theorem relation_typed : Typed world hypotheses relation (.pi .prop (.pi .prop .prop)) :=
  .lambda (key := 1) (type := .pi .prop .prop) .sort (.here _) (fresh_closed (by simp [falsehood, Term.frees])) (.lambda (key := 1) (type := .prop) .sort (.here _) (fresh_closed (by simp [falsehood, Term.placed, Term.frees])) falsehood_typed)
theorem knows_no {of : Term} : hypotheses.Knows of.no ↔ hypotheses.Knows of := by simp [Hypotheses.Knows, falsehood, Term.frees]
theorem knows_at {of argument : Term} : hypotheses.Knows (at_ maker of argument) ↔ hypotheses.Knows of ∧ hypotheses.Knows argument := by simp [Hypotheses.Knows, at_, made, relation, falsehood, Term.applied, Term.frees, or_imp, forall_and]
theorem knows_apply {of argument : Term} : hypotheses.Knows (.apply of argument) ↔ hypotheses.Knows of ∧ hypotheses.Knows argument := by simp [Hypotheses.Knows, Term.frees, or_imp, forall_and]
theorem knows_pi {of argument : Term} : hypotheses.Knows (.pi of argument) ↔ hypotheses.Knows of ∧ hypotheses.Knows argument := by simp [Hypotheses.Knows, Term.frees, or_imp, forall_and]
theorem no_typed {next : Int} (below : hypotheses.Below next) {of : Term} (typed : Typed world hypotheses of .prop) (known : hypotheses.Knows of) : Typed world hypotheses of.no .prop :=
  below.pi known (knows_bare rfl) typed (.here _) falsehood_typed
theorem Function.at {of argument : Term} (f : Function world hypotheses of) (a : Typed world hypotheses argument .prop) : Typed world hypotheses (.apply of argument) .prop :=
  let ⟨_, typed, is⟩ := f hypotheses fun _ _ is => is; .apply (body := .prop) typed is (by simp [Term.Within, Term.frees]) a (.here _)
theorem Function.wider {of : Term} (f : Function world hypotheses of) {more : Hypotheses} (within : ∀ id held, hypotheses id = some held → more id = some held) : Function world more of := fun last still => f last fun id held is => still id held (within id held is)
include stands
theorem function_is : Becomes world hypotheses (quotiented quotient) (.pi .prop .prop) :=
  .past (next := (value.given ["u"] [one_level]).applied [.prop, relation]) (by simp [value, relation, falsehood, Term.given, Term.applied, Term.frees]) (.apply (.apply (.delta stands.type rfl) (.here _)) (.here _))
    (.past (next := .apply (.lambda (.pi .prop (.pi .prop .prop)) (.pi .prop .prop)) relation) (by simp [relation, falsehood, Term.frees]) (.apply .beta (.here _)) .beta)
theorem made_typed {of : Term} (typed : Typed world hypotheses of .prop) : Typed world hypotheses (made maker of) (quotiented quotient) := by
  obtain ⟨_, known⟩ := stands.makes
  exact ((Typed.constant (levels := [one_level]) known rfl).call .sort |>.call relation_typed).call typed
theorem quotiented_typed : Typed world hypotheses (quotiented quotient) (.sort one_level) :=
  ((Typed.constant (levels := [one_level]) stands.type rfl).call .sort).call relation_typed
theorem at_typed {of argument : Term} (one : Typed world hypotheses of .prop) (two : Typed world hypotheses argument .prop) : Typed world hypotheses (at_ maker of argument) .prop :=
  .apply (body := .prop) (made_typed stands one) (function_is stands) (by simp [Term.Within, Term.frees]) two (.here _)
/-- What is said of a function that no binder is open in is a proposition. -/
theorem forth_typed {next : Int} (below : hypotheses.Below next) {of : Term} (f : Function world hypotheses of) (still : ∀ values depth, of.placed values depth = of) (known : hypotheses.Knows of) : Typed world hypotheses (forth maker fun _ => of) .prop := by
  have here := Hypotheses.with_here (hypotheses := hypotheses) (id := next) (type := .prop)
  have now := below.with (type := .prop) (by simp [Term.frees])
  refine below.pi (knows_bare rfl) (knows_pi.mpr ⟨knows_apply.mpr ⟨known, knows_bare rfl⟩, knows_bare rfl⟩) .sort (.here _) ?_
  simp only [Term.placed, still]
  have one : (hypotheses.with next .prop).Knows (.apply of (.free next)) := knows_apply.mpr ⟨known.keeps below, knows_free here⟩
  have there := now.keeps (type := .apply of (.free next)) _ _ here
  exact now.pi one (knows_no.mpr (knows_at.mpr ⟨knows_free here, knows_free here⟩)) ((f.wider below.keeps).at (.free here)) (.here _)
    (no_typed (now.with one) (at_typed stands (.free there) (.free there)) (knows_at.mpr ⟨knows_free there, knows_free there⟩))
theorem back_typed {next : Int} (below : hypotheses.Below next) {of : Term} (f : Function world hypotheses of) (still : ∀ values depth, of.placed values depth = of) (known : hypotheses.Knows of) : Typed world hypotheses (back maker fun _ => of) .prop := by
  have here := Hypotheses.with_here (hypotheses := hypotheses) (id := next) (type := .prop)
  have now := below.with (type := .prop) (by simp [Term.frees])
  refine below.pi (knows_bare rfl) (knows_pi.mpr ⟨knows_bare rfl, knows_apply.mpr ⟨known, knows_bare rfl⟩⟩) .sort (.here _) ?_
  simp only [Term.placed, still]
  have both := (knows_at (maker := maker)).mpr ⟨knows_free here, knows_free here⟩
  have one := knows_no.mpr both
  have there := now.keeps (type := .no (at_ maker (.free next) (.free next))) _ _ here
  refine now.pi one (knows_apply.mpr ⟨known.keeps below, knows_free here⟩) (no_typed now (at_typed stands (.free here) (.free here)) both) (.here _) ?_
  simp only [Term.read, Term.placed, still]
  exact ((f.wider below.keeps).wider now.keeps).at (.free there)
omit stands in
theorem knows_forth {of : Term} : hypotheses.Knows (forth maker fun _ => of) ↔ hypotheses.Knows of := by simp [Hypotheses.Knows, forth, at_, made, relation, falsehood, Term.applied, Term.frees]
omit stands in
theorem knows_back {of : Term} : hypotheses.Knows (back maker fun _ => of) ↔ hypotheses.Knows of := by simp [Hypotheses.Knows, back, at_, made, relation, falsehood, Term.applied, Term.frees]
theorem apart_typed {next : Int} (below : hypotheses.Below next) {of : Term} (f : Function world hypotheses of) (still : ∀ values depth, of.placed values depth = of) (known : hypotheses.Knows of) : Typed world hypotheses (apart maker fun _ => of) .prop := by
  have one := knows_forth (maker := maker).mpr known
  have two := knows_back (maker := maker).mpr known
  refine below.pi one (knows_no.mpr two) (forth_typed stands below f still known) (.here _) ?_
  have same : (Term.no (back maker fun _ => of)).read next = .no (back maker fun _ => of) := by simp [Term.read, back, at_, made, relation, falsehood, Term.applied, Term.placed, still]
  rw [same]
  exact no_typed (below.with one) (back_typed stands (below.with one) (f.wider below.keeps) still (known.keeps below)) (two.keeps below)
/-- A variable of the quotient goes for a function, and so does what is made of a proposition. -/
theorem free_function {id : Int} (is : hypotheses id = some (quotiented quotient)) : Function world hypotheses (.free id) := fun _ still => ⟨_, .free (still _ _ is), function_is stands⟩
theorem made_function {id : Int} (is : hypotheses id = some .prop) : Function world hypotheses (made maker (.free id)) := fun _ still => ⟨_, made_typed stands (.free (still _ _ is)), function_is stands⟩
theorem motive_typed : Typed world .none (motive quotient maker) (.pi (quotiented quotient) .prop) := by
  have here := Hypotheses.with_here (hypotheses := .none) (id := 1) (type := quotiented quotient)
  exact below_none.lambda (body := apart maker .bound) (type := .prop) (knows_bare rfl) (knows_bare rfl) (quotiented_typed stands) (.here _) (apart_typed stands (below_none.with (by simp [quotiented, relation, falsehood, Term.applied, Term.frees])) (free_function stands here) (fun _ _ => rfl) (knows_free here))
theorem diagonal_typed {next : Int} (below : hypotheses.Below next) : Typed world hypotheses (diagonal maker) (.pi .prop .prop) := by
  have here := Hypotheses.with_here (hypotheses := hypotheses) (id := next) (type := .prop)
  have both := (knows_at (maker := maker)).mpr ⟨knows_free here, knows_free here⟩
  exact below.lambda (body := .no (at_ maker (.bound 0) (.bound 0))) (type := .prop) (knows_bare rfl) (knows_bare rfl) .sort (.here _) (no_typed (below.with (by simp [Term.frees])) (at_typed stands (.free here) (.free here)) both)
theorem each_typed : Typed world .none (each maker) (.pi .prop (apart maker fun more => made maker (.bound more))) := by
  let made_ := made maker (.free 1)
  let one := Hypotheses.none.with 1 .prop
  let two := one.with 2 (forth maker fun _ => made_)
  let three := two.with 3 (back maker fun _ => made_)
  let four := three.with 4 (at_ maker (.free 1) (.free 1))
  have here : one 1 = some .prop := rfl
  have f := made_function (maker := maker) stands here
  have known : one.Knows made_ := by simp [Hypotheses.Knows, made_, made, relation, falsehood, Term.applied, Term.frees, one, Hypotheses.with]
  have below_1 : one.Below 2 := below_none.with (by simp [Term.frees])
  have below_2 : two.Below 3 := below_1.with (knows_forth.mpr known)
  have below_3 : three.Below 4 := below_2.with (knows_back.mpr (known.keeps below_1))
  have slip : Typed world three (.lambda (at_ maker (.free 1) (.free 1)) (.apply (.apply (.apply (.free 2) (.free 1)) (.bound 0)) (.bound 0))) (.no (at_ maker (.free 1) (.free 1))) := by
    refine below_3.lambda (sort := .prop) (level := .zero) (knows_at.mpr ⟨knows_free (type := .prop) rfl, knows_free (type := .prop) rfl⟩) ?_ (at_typed stands (.free rfl) (.free rfl)) (.here _) (type := falsehood) ?_
    · simp [Hypotheses.Knows, Term.frees, three, two, one, Hypotheses.with]
    · exact ((Typed.free (key := 2) (type := forth maker fun _ => made_) rfl).call (.free (key := 1) rfl) |>.call (.free (key := 4) rfl)).call (.free (key := 4) rfl)
  have last : Typed world three (.apply (.lambda (at_ maker (.free 1) (.free 1)) (.apply (.apply (.apply (.free 2) (.free 1)) (.bound 0)) (.bound 0))) (.apply (.apply (.free 3) (.free 1)) (.lambda (at_ maker (.free 1) (.free 1)) (.apply (.apply (.apply (.free 2) (.free 1)) (.bound 0)) (.bound 0))))) falsehood :=
    slip.call (((Typed.free (key := 3) (type := back maker fun _ => made_) rfl).call (.free (key := 1) rfl)).call slip)
  have closes : (apart maker fun _ => made_).enclosed 1 false 0 = apart maker fun more => made maker (.bound more) := by simp [Term.enclosed, made_, apart, forth, back, at_, made, relation, falsehood, Term.applied]
  rw [← closes]
  refine below_none.lambda (level := one_level) (knows_bare rfl) (knows_bare rfl) .sort (.here _) ?_
  have still : (Term.no (back maker fun _ => made_)).enclosed 2 false 0 = .no (back maker fun _ => made_) := by simp [Term.enclosed, made_, back, at_, made, relation, falsehood, Term.applied]
  rw [apart, ← still]
  refine below_1.lambda (knows_forth.mpr known) ?_ (forth_typed stands below_1 f (fun _ _ => rfl) known) (.here _) (type := .no (back maker fun _ => made_)) ?_
  · simp [Hypotheses.Knows, each.slip, back, at_, made, relation, falsehood, Term.applied, Term.placed, Term.frees, one, Hypotheses.with]
  refine below_2.lambda (knows_back.mpr (known.keeps below_1)) ?_ (back_typed stands below_2 (f.wider below_1.keeps) (fun _ _ => rfl) (known.keeps below_1)) (.here _) (type := falsehood) last
  simp [Hypotheses.Knows, each.slip, at_, made, relation, falsehood, Term.applied, Term.placed, Term.frees, two, one, Hypotheses.with]
omit stands in
/-- A proof of `∀ P: Prop, of(P) → of(P)`: `of` with the first variable is `now`. -/
theorem same_typed {of now over : Term} (read : of.read 1 = now) (typed : Typed world (Hypotheses.none.with 1 .prop) now .prop) (bare : of.frees = []) (known : (Hypotheses.none.with 1 .prop).Knows now) (apart : now.enclosed 2 false 0 = now)
    (closes : now.enclosed 1 false 0 = of ∧ now.enclosed 1 false 1 = over) : Typed world .none (same of) (.pi .prop (.pi of over)) := by
  subst read; obtain ⟨closes, rfl⟩ := closes
  have below := below_none.with (type := .prop) (by simp [Term.frees])
  suffices Typed world .none (same of) (.pi .prop ((Term.pi (of.read 1) (of.read 1)).enclosed 1 false 0)) by rwa [Term.enclosed, closes] at this
  refine below_none.lambda (body := .lambda of (.bound 0)) (knows_bare rfl) (knows_bare (by simp [Term.frees, bare])) .sort (.here _) (type := .pi (of.read 1) (of.read 1)) ?_
  have := below.lambda (body := .bound 0) known (knows_bare rfl) typed (.here _) (type := of.read 1) (.free Hypotheses.with_here)
  rw [show (1 : Int) + 1 = 2 from rfl, apart] at this
  exact this
omit stands in
/-- The diagonal at a proposition is what it says of it. -/
theorem diagonal_is {id : Int} : Equal world hypotheses (.apply (diagonal maker) (.free id)) (.no (at_ maker (.free id) (.free id))) :=
  .computed (next := .no (at_ maker (.free id) (.free id))) (fun _ is => .named (by simpa [diagonal, at_, made, relation, falsehood, Term.applied, Term.frees] using is)) .beta (.here _)
/-- Closing a term over a variable, computed. -/
local macro "closing" : tactic => `(tactic| simp [Term.read, Term.placed, Term.enclosed, diagonal, at_, made, relation, falsehood, Term.applied])
omit stands in
theorem fresh_first {one other : Term} (bare : one.frees = []) (bare' : other.frees = []) : Fresh .none 1 .prop [one, other] := fresh_closed (by simpa [Term.frees] using ⟨bare, bare'⟩)
omit stands in
theorem fresh_second {domain one other : Term} (a : (Hypotheses.none.with 1 .prop).Knows domain) (b : (Hypotheses.none.with 1 .prop).Knows one) (c : (Hypotheses.none.with 1 .prop).Knows other) : Fresh (Hypotheses.none.with 1 .prop) 2 domain [one, other] :=
  (below_none.with (type := .prop) (by simp [Term.frees])).fresh (by simpa using ⟨a, b, c⟩)
theorem proof_typed : Typed world .none (proof quotient maker inducter) falsehood := by
  obtain ⟨_, known⟩ := stands.inducts
  have below := below_none.with (type := .prop) (by simp [Term.frees])
  have here : (Hypotheses.none.with 1 .prop) 1 = some .prop := rfl
  have no_known : (Hypotheses.none.with 1 .prop).Knows (.no (at_ maker (.free 1) (.free 1))) := knows_no.mpr (knows_at.mpr ⟨knows_free here, knows_free here⟩)
  have at_known : (Hypotheses.none.with 1 .prop).Knows (.apply (diagonal maker) (.free 1)) := knows_apply.mpr ⟨knows_bare rfl, knows_free here⟩
  have no_is := no_typed below (at_typed (world := world) stands (.free here) (.free here)) (knows_at.mpr ⟨knows_free here, knows_free here⟩)
  have diagonal_at : Typed world (Hypotheses.none.with 1 .prop) (.apply (diagonal maker) (.free 1)) .prop := (diagonal_typed stands below).call (.free here)
  have each_is : Equal world .none (.pi .prop (apart maker fun more => made maker (.bound more))) (.pi .prop (.apply (motive quotient maker) (made maker (.bound 0)))) := by
    refine .pi (key := 1) (.here _) (fresh_first rfl rfl) (.turned (.computed (next := apart maker fun _ => made maker (.free 1)) (fun _ is => .named ?_) .beta (.here _)))
    simpa [Term.read, Term.placed, apart, forth, back, motive, at_, made, quotiented, relation, falsehood, Term.applied, Term.frees] using is
  have forth_is : Equal world .none (.pi .prop (.pi (.apply (diagonal maker) (.bound 0)) (.apply (diagonal maker) (.bound 1)))) (forth maker fun _ => diagonal maker) := by
    refine .pi (key := 1) (.here _) (fresh_first rfl rfl) (.pi (key := 2) (.here _) (fresh_second at_known at_known no_known) ?_)
    exact diagonal_is
  have back_is : Equal world .none (.pi .prop (.pi (.no (at_ maker (.bound 0) (.bound 0))) (.no (at_ maker (.bound 1) (.bound 1))))) (back maker fun _ => diagonal maker) := by
    refine .pi (key := 1) (.here _) (fresh_first rfl rfl) (.pi (key := 2) (.here _) (fresh_second no_known no_known at_known) ?_)
    exact .turned diagonal_is
  have shown : Typed world .none ((Term.constant inducter [one_level]).applied [.prop, relation, motive quotient maker, each maker, diagonal maker]) (.apply (motive quotient maker) (diagonal maker)) :=
    ((((Typed.constant (levels := [one_level]) known rfl).call .sort |>.call relation_typed).call (motive_typed stands)).call_as (each_typed stands) each_is).call_as (diagonal_typed stands below_none)
      (.turned (.computed (next := .pi .prop .prop) (by simp [Term.frees]) (function_is stands) (.here _)))
  have one : Typed world .none (.apply ((Term.constant inducter [one_level]).applied [.prop, relation, motive quotient maker, each maker, diagonal maker]) (same (.apply (diagonal maker) (.bound 0)))) (.no (back maker fun _ => diagonal maker)) :=
    .apply (domain := forth maker fun _ => diagonal maker) (body := .no (back maker fun _ => diagonal maker)) shown .beta (fun _ is => absurd is (List.not_mem_nil))
      (same_typed (of := .apply (diagonal maker) (.bound 0)) rfl diagonal_at rfl at_known (by closing) (by closing)) forth_is
  exact one.call_as (same_typed (of := .no (at_ maker (.bound 0) (.bound 0))) rfl no_is rfl no_known (by closing) (by closing)) back_is

/-! ### The value for the type of quotients is one of its type -/

omit stands
abbrev u : Level := .parameter "u"
/-- A type, and a relation on it. -/
def typed_first : Hypotheses := Hypotheses.none.with 1 (.sort u)
def related : Term := .pi (.free 1) (.pi (.free 1) .prop)
theorem below_first : typed_first.Below 2 := below_none.with (by simp [Term.frees])
theorem related_known : typed_first.Knows related := by simp [Hypotheses.Knows, related, Term.frees, typed_first, Hypotheses.with]
theorem below_second : (typed_first.with 2 related).Below 3 := below_first.with related_known
theorem related_typed : Typed world typed_first related (.sort (.imax u (.imax u one_level))) := by
  have known : typed_first.Knows (.free 1) := knows_free (type := .sort u) rfl
  have below := below_first.with known
  exact .pi (key := 2) (.free rfl) (.here _) (below_first.fresh (by simpa using ⟨known, knows_pi.mpr ⟨known, knows_bare rfl⟩⟩))
    (.pi (key := 3) (.free rfl) (.here _) (below.fresh (by simpa using ⟨known.keeps below_first, knows_bare rfl⟩)) .sort (.here _) fun _ => rfl) (.here _) fun _ => rfl
theorem former_typed : ∃ level, Typed world .none former (.sort level) :=
  ⟨_, .pi (key := 1) .sort (.here _) (fresh_closed (by simp [Term.frees])) (.pi (key := 2) related_typed (.here _) (below_first.fresh (by simpa using ⟨related_known, knows_bare rfl⟩)) .sort (.here _) fun _ => rfl) (.here _) fun _ => rfl⟩
theorem value_typed : Typed world .none value former := by
  have known : (typed_first.with 2 related).Knows (.free 1) := knows_free (type := .sort u) rfl
  have arrows : Typed world (typed_first.with 2 related) (.pi (.free 1) (.free 1)) (.sort u) :=
    .pi (key := 3) (level := u) (level' := u) (.free rfl) (.here _) (below_second.fresh (by simpa [Hypotheses.Knows] using known)) (.free rfl) (.here _) fun given_ => by simp [Level.value]
  have inner : Typed world typed_first (.lambda related (.pi (.free 1) (.free 1))) (.pi related (.sort u)) :=
    below_first.lambda (body := .pi (.free 1) (.free 1)) (type := .sort u) related_known (knows_pi.mpr ⟨knows_free (type := .sort u) rfl, knows_free (type := .sort u) rfl⟩) related_typed (.here _) arrows
  exact below_none.lambda (type := .pi related (.sort u)) (body := .lambda (.pi (.bound 0) (.pi (.bound 1) .prop)) (.pi (.bound 1) (.bound 2))) (knows_bare rfl) (knows_bare rfl) .sort (.here _) inner
end Cantor
end Language.Kernel

namespace Language.Kernel
/-! ### The type of the texts may be a type without a case -/

namespace Never
variable (never recursor : Int)
/-- The type without a case; and its recursor's type at any level: `(motive: never -> Sort(v)) -> (it: never) -> motive(it)`. -/
abbrev type : Term := .constant never []
def eliminating (level : Level) : Term := .pi (.pi (type never) (.sort level)) (.pi (type never) (.apply (.bound 1) (.bound 0)))
/-- `(λ(x: falsehood). x)(recursor(λ(it: never). falsehood, ""))`. -/
def proof : Term := .apply (.lambda falsehood (.bound 0)) ((Term.constant recursor [.zero]).applied [.lambda (type never) falsehood, .quoted ""])
/-- The world where that type is the texts'. -/
def texted (world : World) (never : Int) (yes no : Term) : World := { world with text := some (type never), truths := some (yes, no) }
/-- In every world that has the two truths and a type without a case, and whose texts have no type yet, the rules let that type be the texts', and `""` in it proves `∀ A: Prop, A`. -/
theorem a_text_proves_falsehood {world : World} {all : Dependences} {never recursor : Int} {yes no : Term} {block : Block} {v : String} {kind : Kind} (came : world.Came all) (supposes_nothing : world.Supposes_nothing) (textless : world.text = none) (truthless : world.truths = none) (truths : world.Truths yes no)
    (declared : world.declared never = some ⟨[], .sort (.successor .zero), .postulate⟩) (_blocked : world.block never = some block) (_bare : block.families = [⟨never, 0, []⟩]) (eliminates : world.declared recursor = some ⟨[v], eliminating never (.parameter v), kind⟩) :
    ∃ larger, World.Came larger all ∧ larger.Supposes_nothing ∧ ∃ proof, Typed larger .none proof falsehood := by
  refine ⟨texted world never yes no, .literals came textless truthless declared rfl rfl truths, fun id one is postulate => ?_, proof never recursor, ?_⟩
  · rcases supposes_nothing id one is postulate with is | is | is
    · exact .inl is
    · rw [textless] at is; cases is
    · exact .inr (.inr is)
  have closed {domain body : Term} (a : domain.frees = []) (b : body.frees = []) : Fresh .none 1 domain [body] := fresh_closed (by simpa using ⟨a, b⟩)
  have at_zero : Typed (texted world never yes no) .none (.constant recursor [.zero]) (eliminating never .zero) := by
    have := Typed.constant (world := texted world never yes no) (hypotheses := .none) (levels := [.zero]) eliminates rfl
    simpa [eliminating, Term.given, Level.given] using this
  have motive : Typed (texted world never yes no) .none (.lambda (type never) falsehood) (.pi (type never) .prop) :=
    .lambda (key := 1) (type := .prop) (.constant (levels := []) declared rfl) (.here _) (closed rfl rfl) falsehood_typed
  have identity : Typed (texted world never yes no) .none (.lambda falsehood (.bound 0)) (.pi falsehood falsehood) := below_none.lambda (type := falsehood) (body := .bound 0) (knows_bare rfl) (knows_bare rfl) falsehood_typed (.here _) (.free Hypotheses.with_here)
  exact identity.call_as ((at_zero.call motive).call (.text rfl)) (.computed (next := falsehood) (by simp [falsehood, Term.frees]) .beta (.here _))
end Never
end Language.Kernel
#print axioms Language.Kernel.Never.a_text_proves_falsehood

namespace Language.Kernel
/-! ### The two in worlds that came by the rules -/

/-- What a world has besides having come: it is settled, supposes nothing, what its declarations name is declared, and nothing has an id from this one on. -/
structure World.Ready (world : World) (all : Dependences) (first : Int) : Prop where
  came : world.Came all
  settled : world.Settled
  supposes_nothing : world.Supposes_nothing
  positive : 0 < first
  new : ∀ id, first ≤ id → world.declared id = none ∧ world.block id = none
  names : ∀ id, world.declared id ≠ none → ∀ used, all.Names id used → world.declared used ≠ none

section
variable {world : World} {all : Dependences} {first equality : Int} {block : Block}
/-- The quotients' declarations under the ids from `first` on. -/
def quotients (first equality : Int) : List (Int × Entry) := Quotients.parts equality first (first + 1) (first + 2) (first + 3)
def between_worlds (world : World) (first equality : Int) : World := (world.grown (quotients first equality)).making (first + 1)
/-- And then the type of quotients is given `T → T` as its value, as if it had been a promise. -/
def quotients_valued (world : World) (first equality : Int) : World := (between_worlds world first equality).with first ⟨["u"], Cantor.former, .value Cantor.value⟩

/-- In every world that has an equality and no quotients yet, the rules let in the quotients and then a value for their type, and what came proves `∀ A: Prop, A`. -/
theorem quotients_prove_falsehood (ready : world.Ready all first) (none_ : world.made = none) (counted : world.Counted) (is : world.block equality = some block) (equates : block.Equates equality) :
    ∃ larger more, World.Came larger more ∧ larger.Supposes_nothing ∧ ∃ proof, Typed larger .none proof falsehood := by
  have new := ready.new
  have low := ready.positive
  have fresh (id : Int) (high : first ≤ id) : world.declared id = none := (new id high).1
  have opens : world.Opens (quotients first equality) := by
    intro place one at_
    match place, at_ with
    | 0, at_ => cases at_; exact ⟨by simp; omega, fun _ is => by simp [World.grown, fresh] at is, (new _ (by simp)).2⟩
    | 1, at_ => cases at_; exact ⟨by simp; omega, fun _ is => by simp [World.grown, World.with, quotients, Quotients.parts, Quotients.entries, fresh, show first ≤ first + 1 by omega, show first + 1 ≠ first by omega] at is, by simpa [World.grown, World.with, quotients, Quotients.parts, Quotients.entries] using (new (first + 1) (by omega)).2⟩
    | 2, at_ => cases at_; exact ⟨by simp; omega, fun _ is => by simp [World.grown, World.with, quotients, Quotients.parts, Quotients.entries, fresh, show first ≤ first + 2 by omega, show first + 2 ≠ first by omega, show first + 2 ≠ first + 1 by omega] at is, by simpa [World.grown, World.with, quotients, Quotients.parts, Quotients.entries] using (new (first + 2) (by omega)).2⟩
    | 3, at_ => cases at_; exact ⟨by simp; omega, fun _ is => by simp [World.grown, World.with, quotients, Quotients.parts, Quotients.entries, fresh, show first ≤ first + 3 by omega, show first + 3 ≠ first by omega, show first + 3 ≠ first + 1 by omega, show first + 3 ≠ first + 2 by omega] at is, by simpa [World.grown, World.with, quotients, Quotients.parts, Quotients.entries] using (new (first + 3) (by omega)).2⟩
    | _ + 4, at_ => simp [quotients, Quotients.parts, Quotients.entries] at at_
  let more : Dependences := fun id => match (quotients first equality).find? (·.1 = id) with | some one => some ⟨Uses [one.2.1.type], False⟩ | none => all id
  have joined : all.Joined world Entry.Rests (quotients first equality) more := by
    refine ⟨fun id known => ?_, fun one among => ⟨⟨Uses [one.2.1.type], False⟩, ⟨Uses [one.2.1.type], False⟩, fun _ => .rfl, ?_, rfl, fun _ is => is, fun _ is _ => is⟩⟩
    · have : (quotients first equality).find? (·.1 = id) = none := by
        have apart : ¬ first ≤ id := fun high => known (fresh id high)
        simp [quotients, Quotients.parts, Quotients.entries]; omega
      simp only [more, this]
    · simp only [quotients, Quotients.parts, Quotients.entries, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl <;> simp [more, quotients, Quotients.parts, Quotients.entries, List.find?, show first ≠ first + 1 by omega, show first ≠ first + 2 by omega, show first ≠ first + 3 by omega]
  have settled : (between_worlds world first equality).Settled := (Quotients.settles ready.settled (equates.knows counted ready.settled is) 4 opens).making _
  have came_1 : (between_worlds world first equality).Came more := .quotients ready.came none_ ⟨block, is, equates⟩ opens joined settled
  have held (id : Int) : (between_worlds world first equality).declared id = if id = first + 3 then some ⟨["u"], Quotients.induct first (first + 1), .quotient .induct⟩ else if id = first + 2 then some ⟨["u", "v"], Quotients.lift equality first, .quotient .lift⟩ else
      if id = first + 1 then some ⟨["u"], Quotients.of first, .postulate⟩ else if id = first then some ⟨["u"], Quotients.former, .postulate⟩ else world.declared id := rfl
  have here : (between_worlds world first equality).declared first = some ⟨["u"], Cantor.former, .postulate⟩ := by
    rw [held, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
  have free : (between_worlds world first equality).Free first ⟨["u"], Cantor.former, .value Cantor.value⟩ := by
    refine ⟨fun before was => ?_, (new first (Int.le_refl _)).2⟩
    rw [here] at was; cases was
    refine ⟨rfl, fun text => ?_⟩
    obtain ⟨_, there⟩ := ready.settled.literals _ (show world.text = _ from text) (first, 0) (by simp [Term.named])
    rw [fresh first (Int.le_refl _)] at there; cases there
  obtain ⟨_, typed⟩ := Cantor.former_typed (world := between_worlds world first equality)
  have licensed : Licensed (between_worlds world first equality) .none ⟨["u"], Cantor.former, .value Cantor.value⟩ false (some Cantor.value) := by
    refine ⟨?_, ⟨_, _, typed, .here _, nofun⟩, fun value is => by cases is; exact ⟨_, Cantor.value_typed, .here _⟩, nofun⟩
    simp [Term.Owns, Cantor.former, Cantor.value, Term.parameters, Level.parameters]
  have settled_2 : (quotients_valued world first equality).Settled := settled.with (by omega) free (by simp [Cantor.former, Fit]) (by simp [Cantor.former, Term.Founded, Term.named]) (.value ⟨by simp [Cantor.value, Fit], by simp [Cantor.value, Term.Founded, Term.named]⟩)
  have came_2 := World.Became.declares (own := False) came_1 free (.value Cantor.value false) licensed (by rintro used ⟨term, among, uses⟩; simp at among; rcases among with rfl | rfl <;> simp [Cantor.former, Cantor.value, Term.uses] at uses) settled_2
  have now (id : Int) (apart : id ≠ first) : (quotients_valued world first equality).declared id = (between_worlds world first equality).declared id := World.with_apart apart
  refine ⟨_, _, came_2, fun id declared known postulate => ?_, _, Cantor.proof_typed (quotient := first) (maker := first + 1) (inducter := first + 3) ⟨World.with_here, ⟨.postulate, ?_⟩, ⟨.quotient .induct, ?_⟩⟩⟩
  · by_cases same : id = first
    · subst same; rw [World.with_here] at known; cases known; cases postulate
    · replace known := (now id same).symm.trans known
      rw [held] at known
      split at known
      · cases known; cases postulate
      split at known
      · cases known; cases postulate
      split at known
      · exact .inr (.inr ⟨_, rfl, .inl ‹_›⟩)
      rcases ready.supposes_nothing id declared known postulate with is | is | ⟨_, is, _⟩
      · exact .inl is
      · exact .inr (.inl is)
      · rw [none_] at is; cases is
  · refine (now _ (by omega)).trans ?_
    rw [held, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
  · refine (now _ (by omega)).trans ?_
    rw [held, ite_eq_left rfl]; rfl
end
end Language.Kernel
#print axioms Language.Kernel.quotients_prove_falsehood

namespace Language.Kernel
/-! ### A comparison computed by equations that were only promised -/

namespace Promised
/-- The words the equations of `atMost` are written in, each a constant. -/
structure Words where
  number : Int
  zero : Int
  successor : Int
  truth : Int
  yes : Int
  no : Int
  equality : Int
  reflexive : Int
abbrev word (id : Int) : Term := .constant id []
variable (w : Words) (f : Int)
def equal (left right : Term) : Term := (Term.constant w.equality [one_level]).applied [word w.truth, left, right]
def call (one other : Term) : Term := .apply (.apply (word f) one) other
def next (of : Term) : Term := .apply (word w.successor) of
/-- `(m, n) ↦ yes`: every count is at most every other. -/
def always : Term := .lambda (word w.number) (.lambda (word w.number) (word w.yes))
def comparing : Term := .pi (word w.number) (.pi (word w.number) (word w.truth))
/-- `f(0, n) = yes`, `f(m + 1, 0) = no` and `f(m + 1, n + 1) = f(m, n)`, as the shortcut asks for them. -/
def laws : List Term := [.pi (word w.number) (equal w (call f (word w.zero) (.bound 0)) (word w.yes)), .pi (word w.number) (equal w (call f (next w (.bound 0)) (word w.zero)) (word w.no)),
  .pi (word w.number) (.pi (word w.number) (equal w (call f (next w (.bound 1)) (next w (.bound 0))) (call f (.bound 1) (.bound 0))))]
/-- `yes = yes`. -/
def same : Term := (Term.constant w.reflexive [one_level]).applied [word w.truth, word w.yes]
/-- `f(1, 0)`, which is `no` by the shortcut and `yes` by the function. -/
def between : Term := call f (.numeral 1) (.numeral 0)
/-- `yes = f(1, 0)`, which goes for `yes = no`. -/
def slip : Term := .apply (.lambda (equal w (word w.yes) (between f)) (.bound 0)) (same w)
def proofs : List Term := [.lambda (word w.number) (same w), .lambda (word w.number) (slip w f), .lambda (word w.number) (.lambda (word w.number) (same w))]
def wrong : Term := .apply (.lambda (equal w (word w.yes) (word w.no)) (.bound 0)) (slip w f)

/-- What the words are declared as. -/
structure Known (world : World) : Prop where
  number : ∃ kind, world.declared w.number = some ⟨[], .sort one_level, kind⟩
  zero : ∃ kind, world.declared w.zero = some ⟨[], word w.number, kind⟩
  successor : ∃ kind, world.declared w.successor = some ⟨[], .pi (word w.number) (word w.number), kind⟩
  truth : ∃ kind, world.declared w.truth = some ⟨[], .sort one_level, kind⟩
  yes : ∃ kind, world.declared w.yes = some ⟨[], word w.truth, kind⟩
  no : ∃ kind, world.declared w.no = some ⟨[], word w.truth, kind⟩
  equality : ∃ u kind, world.declared w.equality = some ⟨[u], .pi (.sort (.parameter u)) (.pi (.bound 0) (.pi (.bound 1) .prop)), kind⟩
  reflexive : ∃ u kind, world.declared w.reflexive = some ⟨[u], .pi (.sort (.parameter u)) (.pi (.bound 0) ((Term.constant w.equality [.parameter u]).applied [.bound 1, .bound 0, .bound 0])), kind⟩
variable {w} {f} (known : Known w world)
include known
theorem number_typed : Typed world hypotheses (word w.number) (.sort one_level) := let ⟨_, is⟩ := known.number; .constant (levels := []) is rfl
theorem truth_typed : Typed world hypotheses (word w.truth) (.sort one_level) := let ⟨_, is⟩ := known.truth; .constant (levels := []) is rfl
theorem yes_typed : Typed world hypotheses (word w.yes) (word w.truth) := let ⟨_, is⟩ := known.yes; .constant (levels := []) is rfl
theorem no_typed : Typed world hypotheses (word w.no) (word w.truth) := let ⟨_, is⟩ := known.no; .constant (levels := []) is rfl
theorem zero_typed : Typed world hypotheses (word w.zero) (word w.number) := let ⟨_, is⟩ := known.zero; .constant (levels := []) is rfl
theorem next_typed {of : Term} (typed : Typed world hypotheses of (word w.number)) : Typed world hypotheses (next w of) (word w.number) := let ⟨_, is⟩ := known.successor; (Typed.constant (levels := []) is rfl).call typed
theorem equal_typed {one other : Term} (a : Typed world hypotheses one (word w.truth)) (b : Typed world hypotheses other (word w.truth)) : Typed world hypotheses (equal w one other) .prop := by
  obtain ⟨u, _, is⟩ := known.equality
  have := Typed.constant (world := world) (hypotheses := hypotheses) (levels := [one_level]) is rfl
  simp only [Term.given, Level.given, List.mem_singleton, ↓reduceIte, List.idxOf_cons_self, List.getElem?_cons_zero, Option.getD_some] at this
  exact ((this.call (truth_typed known)).call a).call b
theorem same_typed : Typed world hypotheses (same w) (equal w (word w.yes) (word w.yes)) := by
  obtain ⟨u, _, is⟩ := known.reflexive
  have := Typed.constant (world := world) (hypotheses := hypotheses) (levels := [one_level]) is rfl
  simp only [Term.given, Level.given, Term.applied, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.mem_singleton, ↓reduceIte, List.idxOf_cons_self, List.getElem?_cons_zero, Option.getD_some] at this
  exact (this.call (truth_typed known)).call (yes_typed known)
/-- A proof of one closed equation goes for another whose sides are equal to its own. -/
theorem converted {of one other : Term} {next : Int} (below : hypotheses.Below next) (bare : (equal w one other).frees = []) (closed : (equal w one other).placed [of] 0 = equal w one other) (free : (equal w one other).enclosed next false 0 = equal w one other)
    (a : Typed world hypotheses one (word w.truth)) (b : Typed world hypotheses other (word w.truth)) {one' other' : Term} (typed : Typed world hypotheses of (equal w one' other')) (left : Equal world hypotheses one' one) (right : Equal world hypotheses other' other) :
    Typed world hypotheses (.apply (.lambda (equal w one other) (.bound 0)) of) (equal w one other) := by
  have identity := below.lambda (body := .bound 0) (type := equal w one other) (knows_bare bare) (knows_bare rfl) (equal_typed known a b) (.here _) (.free Hypotheses.with_here)
  rw [free] at identity
  have := identity.call_as typed (.apply (.apply (.here _) left) right)
  rwa [closed] at this
omit known
/-- The function gives `yes` whatever it is given. -/
structure Computes (w : Words) (f : Int) (world : World) : Prop where
  function : world.declared f = some ⟨[], comparing w, .value (always w)⟩
theorem call_is (computes : Computes w f world) {one other : Term} : Becomes world hypotheses (call f one other) (word w.yes) :=
  .past (next := .apply (.apply (always w) one) other) (fun _ is => .named (by simpa [call, always, Term.frees] using is)) (.apply (.apply (.delta (levels := []) computes.function rfl) (.here _)) (.here _))
    (.past (next := .apply (.lambda (word w.number) (word w.yes)) other) (fun _ is => .named (by simp [Term.frees] at is ⊢; exact .inr (.inr is))) (.apply .beta (.here _)) .beta)
theorem call_equal (computes : Computes w f world) {one other : Term} : Equal world hypotheses (word w.yes) (call f one other) := .turned (.computed (by simp [Term.frees]) (call_is computes) (.here _))
/-- What the world must hold for it to be computed as the shortcut. -/
structure Bound (w : Words) (f : Int) (world : World) : Prop where
  shortcut : world.shortcut f .atMost
  counting : world.counting = some ⟨word w.number, word w.zero, word w.successor, word w.yes, word w.no⟩
theorem between_is (bound : Bound w f world) : Equal world hypotheses (between f) (word w.no) := .computed (by simp [Term.frees]) (.shortcut bound.shortcut bound.counting (a := 1) (b := 0) rfl rfl (.above (by decide))) (.here _)
omit known in
theorem sides {hypotheses : Hypotheses} {a b a' b' : Term} (left : Equal world hypotheses a a') (right : Equal world hypotheses b b') : Equal world hypotheses (equal w a b) (equal w a' b') := .apply (.apply (.here _) left) right
include known
omit known in
theorem call_typed (computes : Computes w f world) {one other : Term} (a : Typed world hypotheses one (word w.number)) (b : Typed world hypotheses other (word w.number)) : Typed world hypotheses (call f one other) (word w.truth) :=
  ((Typed.constant (levels := []) computes.function rfl).call a).call b
omit known in
theorem between_typed (computes : Computes w f world) (bound : Bound w f world) : Typed world hypotheses (between f) (word w.truth) :=
  call_typed computes (.number (counting := ⟨_, _, _, _, _⟩) (n := 1) rfl bound.counting) (.number (counting := ⟨_, _, _, _, _⟩) (n := 0) rfl bound.counting)
theorem slip_typed (computes : Computes w f world) (bound : Bound w f world) {next : Int} (below : hypotheses.Below next) : Typed world hypotheses (slip w f) (equal w (word w.yes) (between f)) :=
  converted known below rfl rfl (by simp [equal, between, call, Term.applied, Term.enclosed]) (yes_typed known) (between_typed computes bound) (same_typed known) (.here _) (call_equal computes)
/-- A proof that `yes` is `no`. -/
theorem wrong_typed (computes : Computes w f world) (bound : Bound w f world) : Typed world .none (wrong w f) (equal w (word w.yes) (word w.no)) :=
  converted known below_none rfl rfl (by simp [equal, Term.applied, Term.enclosed]) (yes_typed known) (no_typed known) (slip_typed known computes bound below_none) (.here _) (between_is bound)
theorem comparing_typed : ∃ level, Typed world .none (comparing w) (.sort level) := by
  refine ⟨_, .pi (key := 1) (number_typed known) (.here _) (fresh_closed ?_) (.pi (key := 1) (number_typed known) (.here _) (fresh_closed ?_) (truth_typed known) (.here _) fun _ => rfl) (.here _) fun _ => rfl⟩ <;> simp [Term.placed, Term.frees]
/-- A function of a count whose result rests on no variable. -/
theorem over_number {next : Int} (below : hypotheses.Below next) {body type : Term} (bare : body.frees = []) (still : type.enclosed next false 0 = type) (typed : Typed world (hypotheses.with next (word w.number)) (body.read next) type) : Typed world hypotheses (.lambda (word w.number) body) (.pi (word w.number) type) := by
  have := below.lambda (knows_bare rfl) (knows_bare bare) (number_typed known) (.here _) typed
  rwa [still] at this
omit known in
theorem below_first : (Hypotheses.none.with 1 (word w.number)).Below 2 := below_none.with (by simp [Term.frees])
theorem always_typed : Typed world .none (always w) (comparing w) :=
  over_number known below_none rfl (by simp [Term.enclosed]) (over_number known below_first rfl (by simp [Term.enclosed]) (yes_typed known))
/-- Each equation is a proposition. -/
theorem laws_typed (computes : Computes w f world) : ∀ law ∈ laws w f, Typed world .none law .prop := by
  have here := Hypotheses.with_here (hypotheses := .none) (id := 1) (type := word w.number)
  have below := below_none.with (type := word w.number) (by simp [Term.frees])
  have there := below.keeps (type := word w.number) _ _ here
  have here' := Hypotheses.with_here (hypotheses := Hypotheses.none.with 1 (word w.number)) (id := 2) (type := word w.number)
  simp only [laws, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact below_none.pi (knows_bare rfl) (knows_bare rfl) (number_typed known) (.here _) (equal_typed known (call_typed computes (zero_typed known) (.free here)) (yes_typed known))
  · exact below_none.pi (knows_bare rfl) (knows_bare rfl) (number_typed known) (.here _) (equal_typed known (call_typed computes (next_typed known (.free here)) (zero_typed known)) (no_typed known))
  · refine below_none.pi (knows_bare rfl) (knows_bare rfl) (number_typed known) (.here _) (below.pi (knows_bare rfl) (by simp [Hypotheses.Knows, equal, call, next, Term.applied, Term.placed, Term.frees, Hypotheses.with]) (number_typed known) (.here _) ?_)
    exact equal_typed known (call_typed computes (next_typed known (.free there)) (next_typed known (.free here'))) (call_typed computes (.free there) (.free here'))
/-- Each has its proof, once the function is computed as the shortcut that they fix. -/
theorem proofs_typed (computes : Computes w f world) (bound : Bound w f world) : ∀ (place : Nat) law proof, (laws w f)[place]? = some law → (proofs w f)[place]? = some proof → ∃ given_, Typed world .none proof given_ ∧ Equal world .none given_ law := by
  have below := below_none.with (type := word w.number) (by simp [Term.frees])
  have fresh_1 {a b : Term} (a_is : a.frees = []) (b_is : b.frees = []) : Fresh .none 1 (word w.number) [a, b] := fresh_closed (by simpa [Term.frees] using ⟨a_is, b_is⟩)
  intro place law proof is is'
  match place with
  | 0 =>
    cases is; cases is'
    refine ⟨.pi (word w.number) (equal w (word w.yes) (word w.yes)), over_number known below_none rfl (by simp [equal, Term.applied, Term.enclosed]) (same_typed known), .pi (key := 1) (.here _) (fresh_1 rfl rfl) ?_⟩
    exact sides (call_equal computes) (.here _)
  | 1 =>
    cases is; cases is'
    refine ⟨.pi (word w.number) (equal w (word w.yes) (between f)), over_number known below_none rfl (by simp [equal, between, call, Term.applied, Term.enclosed]) (slip_typed known computes bound below), .pi (key := 1) (.here _) (fresh_1 rfl rfl) ?_⟩
    exact sides (call_equal computes) (between_is bound)
  | 2 =>
    cases is; cases is'
    refine ⟨.pi (word w.number) (.pi (word w.number) (equal w (word w.yes) (word w.yes))), over_number known below_none rfl (by simp [equal, Term.applied, Term.enclosed]) (over_number known below_first rfl (by simp [equal, Term.applied, Term.enclosed]) (same_typed known)),
      .pi (key := 1) (.here _) (fresh_1 rfl rfl) (.pi (key := 2) (.here _) (below.fresh ?_) ?_)⟩
    · simp [equal, call, next, Term.applied, Term.placed, Term.frees, Hypotheses.with]
    · exact sides (call_equal computes) (call_equal computes)
  | _ + 3 => simp [laws] at is
/-- A term whose levels are as many as its constants' declarations have, all of them declared. -/
def Formed (world : World) (term : Term) : Prop := Fit world [] 0 term ∧ term.Founded world
theorem first_formed : Formed world (comparing w) ∧ Formed world (always w) := by
  obtain ⟨_, a⟩ := known.number; obtain ⟨_, b⟩ := known.truth; obtain ⟨_, c⟩ := known.yes
  simp [Formed, comparing, always, Fit, Term.Founded, Term.named, a, b, c]
theorem formed (computes : Computes w f world) : ∀ term ∈ laws w f ++ proofs w f, Formed world term := by
  obtain ⟨_, a⟩ := known.number; obtain ⟨_, b⟩ := known.truth; obtain ⟨_, c⟩ := known.yes; obtain ⟨_, d⟩ := known.no; obtain ⟨_, e⟩ := known.zero; obtain ⟨_, g⟩ := known.successor
  obtain ⟨_, _, h⟩ := known.equality; obtain ⟨_, _, i⟩ := known.reflexive; have j := computes.function
  simp [Formed, laws, proofs, equal, call, next, same, slip, between, Term.applied, Fit, Term.Founded, Term.named, a, b, c, d, e, g, h, i, j]
  and_intros <;> grind
omit known in
theorem owned : ∀ term ∈ comparing w :: always w :: laws w f ++ proofs w f, term.Owns [] := by
  simp [Term.Owns, comparing, always, laws, proofs, equal, call, next, same, slip, between, Term.applied, Term.parameters, Level.parameters]
theorem first_uses : ∀ term ∈ [comparing w, always w], ∀ used, term.uses used → world.declared used ≠ none := by
  obtain ⟨_, a⟩ := known.number; obtain ⟨_, b⟩ := known.truth; obtain ⟨_, c⟩ := known.yes
  simp only [comparing, always, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Term.uses]
  grind
/-- The words and the function: what all of these terms name. -/
theorem uses_known : ∀ term ∈ comparing w :: always w :: laws w f ++ proofs w f, ∀ used, term.uses used → world.declared used ≠ none ∨ used = f := by
  obtain ⟨_, a⟩ := known.number; obtain ⟨_, b⟩ := known.truth; obtain ⟨_, c⟩ := known.yes; obtain ⟨_, d⟩ := known.no; obtain ⟨_, e⟩ := known.zero; obtain ⟨_, g⟩ := known.successor
  obtain ⟨_, _, h⟩ := known.equality; obtain ⟨_, _, i⟩ := known.reflexive
  simp only [comparing, always, laws, proofs, equal, call, next, same, slip, between, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Term.applied, List.foldl_cons, List.foldl_nil, Term.uses]
  grind
omit known in
/-- A larger world that keeps what these are declared as. -/
theorem Known.kept (known : Known w world) {larger : World} (keeps : ∀ id, world.declared id ≠ none → larger.declared id = world.declared id) : Known w larger := by
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, d⟩, ⟨_, e⟩, ⟨_, g⟩, ⟨_, _, h⟩, ⟨_, _, i⟩⟩ := known
  have is {id : Int} {declared : Declared} (was : world.declared id = some declared) : larger.declared id = some declared := (keeps id (by simp [was])).trans was
  exact ⟨⟨_, is a⟩, ⟨_, is b⟩, ⟨_, is c⟩, ⟨_, is d⟩, ⟨_, is e⟩, ⟨_, is g⟩, ⟨_, _, is h⟩, ⟨_, _, is i⟩⟩
end Promised
end Language.Kernel

namespace Language.Kernel.Promised
variable {world : World} {all : Dependences} {first : Int} {w : Words}
/-- One declaration more that keeps what was declared: a new one, or a law's proof for the law. -/
theorem declared_more (came : world.Came all) (settled : world.Settled) {id : Int} {declared : Declared} {law : Bool} {offered : Option Term} (named : id ≠ 0) (free : world.Free id declared) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
    (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) (type : Formed world declared.type) (kind : Direct (Formed world) declared.kind) :
    (world.with id declared).Came (all.with id ⟨Uses (declared.type :: offered.toList), False⟩) ∧ (world.with id declared).Settled :=
  have now := settled.with named free type.1 type.2 kind
  ⟨.declares came free by_ licensed apart now, now⟩
/-- What these declarations name leads to none but them. -/
theorem reaches_known {known : Int → Prop} (closed : ∀ id, known id → ∀ used, all.Names id used → known used) {used last : Int} (is : known used) (reaches : all.Reaches used last) : known last := by
  induction reaches with
  | here => exact is
  | through names _ ih => exact ih (closed _ is _ names)

/-- A world on the way: what was declared stays, the function is declared, and all came by the rules. -/
structure Stage (world : World) (all : Dependences) (w : Words) (f : Int) (now : World) (names : Dependences) : Prop where
  came : now.Came names
  settled : now.Settled
  still : ∀ id < f, now.declared id = world.declared id ∧ names id = all id
  function : now.declared f = some ⟨[], comparing w, .value (always w)⟩
  named : ∃ own, names f = some ⟨Uses [comparing w, always w], own⟩
  same : now.block = world.block ∧ now.counting = world.counting ∧ now.text = world.text ∧ now.truths = world.truths ∧ now.made = world.made
section
variable {f : Int} {now : World} {names : Dependences} (known : Known w world) (ready : world.Ready all f)
include ready
theorem World.Ready.fresh {id : Int} (high : f ≤ id) : world.declared id = none := (ready.new id high).1
theorem old {id : Int} (is : world.declared id ≠ none) : id < f := Int.not_le.mp fun high => is (ready.new id high).1
theorem textless {id : Int} (high : f ≤ id) : world.text ≠ some (.constant id []) := fun text => by
  obtain ⟨_, there⟩ := ready.settled.literals _ text (id, 0) (by simp [Term.named])
  rw [(ready.new id high).1] at there; cases there
include known
theorem Stage.knows (stage : Stage world all w f now names) : Known w now := known.kept fun id is => (stage.still id (old ready is)).1
/-- The function comes in. -/
theorem Stage.starts : Stage world all w f (world.with f ⟨[], comparing w, .value (always w)⟩) (all.with f ⟨Uses [comparing w, always w], False⟩) := by
  have low := ready.positive
  obtain ⟨_, typed⟩ := comparing_typed known
  have formed := first_formed known
  have fresh := (ready.new f (Int.le_refl _)).1
  have ⟨came, settled⟩ := declared_more (declared := ⟨[], comparing w, .value (always w)⟩) (law := false) (offered := some (always w)) ready.came ready.settled (id := f) (by omega) ⟨fun before was => absurd (fresh.symm.trans was) nofun, (ready.new f (Int.le_refl _)).2⟩ (.value _ _)
    ⟨fun term among => owned (w := w) (f := f) term (by simp at among; rcases among with rfl | rfl <;> simp), ⟨_, _, typed, .here _, nofun⟩, fun value is => by cases is; exact ⟨_, always_typed known, .here _⟩, nofun⟩
    (fun used ⟨term, among, uses⟩ reaches => reaches_known ready.names (first_uses known term (by simpa using among) used uses) reaches fresh) formed.1 (.value formed.2)
  exact ⟨came, settled, fun id less => ⟨World.with_apart (by omega), by simp [Dependences.with]; omega⟩, World.with_here, ⟨False, by simp [Dependences.with]⟩, rfl, rfl, rfl, rfl, rfl⟩
/-- A law comes in, supposed or with its proof. -/
theorem Stage.law (stage : Stage world all w f now names) {place : Nat} {law : Term} (is : (laws w f)[place]? = some law) {kind : Kind} {offered : Option Term} (by_ : kind.By true offered ∨ kind = .postulate ∧ offered = none)
    (free : ∀ before, now.declared (f + 1 + place) = some before → before = ⟨[], law, .postulate⟩) (proven : ∀ value, offered = some value → kind = .value value ∧ (proofs w f)[place]? = some value ∧ Bound w f now) :
    ∃ names', Stage world all w f (now.with (f + 1 + place) ⟨[], law, kind⟩) names' := by
  have low := ready.positive
  have known' := stage.knows known ready
  have computes : Computes w f now := ⟨stage.function⟩
  have among := List.mem_of_getElem? is
  have named {term : Term} (is : term = law ∨ offered = some term) : term ∈ laws w f ++ proofs w f := is.elim (fun is => List.mem_append_left _ (is ▸ among)) fun is => List.mem_append_right _ (List.mem_of_getElem? (proven _ is).2.1)
  have kinds : kind.By false offered ∧ Direct (Formed now) kind := by
    rcases by_ with by_ | ⟨rfl, rfl⟩
    · cases by_ with | value value => exact ⟨.value _ _, .value (formed known' computes _ (named (.inr rfl)))⟩
    · exact ⟨.supposed, .postulate⟩
  have free' : now.Free (f + 1 + place) ⟨[], law, kind⟩ := ⟨fun before was => ⟨free before was, by rw [stage.same.2.2.1]; exact textless ready (by omega)⟩, by rw [stage.same.1]; exact (ready.new _ (by omega)).2⟩
  have apart : ∀ used, Uses (law :: offered.toList) used → ¬ names.Reaches used (f + 1 + place) := by
    rintro used ⟨term, among, uses⟩ reaches
    have uses := uses_known known (f := f) term (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (named (by simpa [eq_comm] using among)))) used uses
    have := reaches_known (known := fun id => world.declared id ≠ none ∨ id = f) (fun id is used names_ => by
      obtain ⟨one, told, uses⟩ := names_
      rcases is with is | rfl
      · rw [(stage.still id (old ready is)).2] at told; exact .inl (ready.names id is used ⟨one, told, uses⟩)
      · obtain ⟨_, named⟩ := stage.named
        rw [named] at told; cases told
        obtain ⟨term, among, uses⟩ := uses
        exact .inl (first_uses known term among used uses)) uses reaches
    rcases this with is | is
    · exact absurd (old ready is) (by omega)
    · omega
  have ⟨came, settled⟩ := declared_more (declared := ⟨[], law, kind⟩) (law := false) stage.came stage.settled (id := f + 1 + place) (by omega) free' kinds.1
    ⟨fun term among => owned (w := w) (f := f) term (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (named (by simpa [eq_comm] using among)))), ⟨_, _, laws_typed known' computes law among, .here _, nofun⟩,
      fun value given_ => proofs_typed known' computes (proven value given_).2.2 place law value is (proven value given_).2.1, fun operation row => by rcases by_ with by_ | ⟨rfl, _⟩ <;> cases row; cases by_⟩ apart (formed known' computes law (named (.inl rfl))) kinds.2
  refine ⟨_, came, settled, fun id less => ⟨(World.with_apart (by omega)).trans (stage.still id less).1, ?_⟩, (World.with_apart (by omega)).trans stage.function, ?_, stage.same⟩
  · rw [← (stage.still id less).2]; simp [Dependences.with]; omega
  · obtain ⟨own, named⟩ := stage.named; exact ⟨own, by rw [← named]; simp [Dependences.with]; omega⟩
end

/-- In every world that has the counts, the truths and an equality, the rules let in a function and three laws of it, bind it by those laws and then let each law be proven by that binding: what came supposes nothing and proves that `yes` is `no`. -/
theorem promised_laws_prove_yes_is_no (ready : world.Ready all first) (known : Known w world) (counting : world.counting = some ⟨word w.number, word w.zero, word w.successor, word w.yes, word w.no⟩)
    (equality : ∃ block, world.block w.equality = some block ∧ block.Equates w.equality) {split : Int} (chooses : world.Chooses (word w.no) (word w.yes) split) :
    ∃ larger more, World.Came larger more ∧ larger.Supposes_nothing ∧ ∃ proof, Typed larger .none proof (equal w (word w.yes) (word w.no)) := by
  have low := ready.positive
  have fresh (id : Int) (high : first ≤ id) : world.declared id = none := (ready.new id high).1
  have supposing : ∀ {now : World} {names : Dependences}, Stage world all w first now names → ∀ {place : Nat} {law : Term}, (laws w first)[place]? = some law → now.declared (first + 1 + place) = none → ∃ names', Stage world all w first (now.with (first + 1 + place) ⟨[], law, .postulate⟩) names' :=
    fun stage _ _ is none_ => stage.law known ready is (.inr ⟨rfl, rfl⟩) (fun _ was => by rw [none_] at was; cases was) nofun
  let l0 := ((laws w first)[0]?.getD .prop)
  let l1 := ((laws w first)[1]?.getD .prop)
  let l2 := ((laws w first)[2]?.getD .prop)
  have stage_1 := Stage.starts known ready
  obtain ⟨_, stage_2⟩ := supposing stage_1 (place := 0) (law := l0) rfl (by rw [World.with_apart (by omega)]; exact fresh _ (by omega))
  obtain ⟨_, stage_3⟩ := supposing stage_2 (place := 1) (law := l1) rfl (by rw [World.with_apart (by omega), World.with_apart (by omega)]; exact fresh _ (by omega))
  obtain ⟨_, stage_4⟩ := supposing stage_3 (place := 2) (law := l2) rfl (by rw [World.with_apart (by omega), World.with_apart (by omega), World.with_apart (by omega)]; exact fresh _ (by omega))
  generalize is_4 : World.with _ (first + 1 + (2 : Nat)) _ = four at stage_4
  have has_0 : four.declared (first + 1 + (0 : Nat)) = some ⟨[], l0, .postulate⟩ := by rw [← is_4, World.with_apart (by omega), World.with_apart (by omega), World.with_here]
  have has_1 : four.declared (first + 1 + (1 : Nat)) = some ⟨[], l1, .postulate⟩ := by rw [← is_4, World.with_apart (by omega), World.with_here]
  have has_2 : four.declared (first + 1 + (2 : Nat)) = some ⟨[], l2, .postulate⟩ := by rw [← is_4, World.with_here]
  have beyond (id : Int) (high : first + 4 ≤ id) : four.declared id = none := by
    rw [← is_4, World.with_apart (by omega), World.with_apart (by omega), World.with_apart (by omega), World.with_apart (by omega)]; exact fresh _ (by omega)
  have binds : four.Binds first .atMost := by
    refine ⟨first, ⟨⟨word w.number, word w.zero, word w.successor, word w.yes, word w.no⟩, word w.truth, .prop, w.equality, split, .prop, .prop⟩, fun _ => .prop, ⟨by rw [stage_4.same.2.1]; exact counting, by rw [stage_4.same.1]; exact equality, ?_, nofun, nofun⟩, ?_⟩
    · obtain ⟨at_no, at_yes, levels, type, facts, a, b, is, rest⟩ := chooses
      exact ⟨at_no, at_yes, levels, type, facts, a, b, (stage_4.still split (old ready (by simp [is]))).1.trans is, rest⟩
    · have : (Wording.fixing ⟨⟨word w.number, word w.zero, word w.successor, word w.yes, word w.no⟩, word w.truth, .prop, w.equality, split, .prop, .prop⟩ (fun _ => .prop) (.constant first []) (.constant first []) .atMost) = [l0, l1, l2] := by
        simp [Wording.fixing, Wording.truths, Wording.equal, Wording.every, Wording.call, Wording.next, Wording.m, Wording.n, l0, l1, l2, laws, equal, call, next, Term.applied, Term.enclosed, Term.loose, one_up]
      rw [this]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, _, has_0, rfl, rfl⟩, ⟨_, _, has_1, rfl, rfl⟩, ⟨_, _, has_2, rfl, rfl⟩⟩
  have stage_5 : Stage world all w first (four.binding first .atMost) _ := ⟨.binds stage_4.came (by omega) binds, stage_4.settled.binding _ _, stage_4.still, stage_4.function, stage_4.named, stage_4.same⟩
  have bound_5 : Bound w first (four.binding first .atMost) := ⟨.inl ⟨rfl, rfl⟩, stage_4.same.2.1.trans counting⟩
  obtain ⟨_, stage_6⟩ := stage_5.law known ready (place := 0) (law := l0) rfl (.inl (.value ((proofs w first)[0]?.getD .prop) true)) (fun _ was => Option.some.inj (was.symm.trans has_0)) fun value is => by cases is; exact ⟨rfl, rfl, bound_5⟩
  obtain ⟨_, stage_7⟩ := stage_6.law known ready (place := 1) (law := l1) rfl (.inl (.value ((proofs w first)[1]?.getD .prop) true)) (fun _ was => by rw [World.with_apart (by omega)] at was; exact Option.some.inj (was.symm.trans has_1)) fun value is => by cases is; exact ⟨rfl, rfl, bound_5.1, bound_5.2⟩
  obtain ⟨_, stage_8⟩ := stage_7.law known ready (place := 2) (law := l2) rfl (.inl (.value ((proofs w first)[2]?.getD .prop) true)) (fun _ was => by rw [World.with_apart (by omega), World.with_apart (by omega)] at was; exact Option.some.inj (was.symm.trans has_2)) fun value is => by cases is; exact ⟨rfl, rfl, bound_5.1, bound_5.2⟩
  generalize is_8 : World.with _ (first + 1 + (2 : Nat)) _ = eight at stage_8
  have bound_8 : Bound w first eight := by rw [← is_8]; exact ⟨bound_5.1, bound_5.2⟩
  refine ⟨_, _, stage_8.came, fun id declared is postulate => ?_, _, wrong_typed (stage_8.knows known ready) ⟨stage_8.function⟩ bound_8⟩
  rcases Int.lt_or_le id first with less | high
  · rw [(stage_8.still id less).1] at is
    rw [stage_8.same.1, stage_8.same.2.2.1, stage_8.same.2.2.2.2]; exact ready.supposes_nothing id declared is postulate
  exfalso
  have : id = first ∨ id = first + 1 + (0 : Nat) ∨ id = first + 1 + (1 : Nat) ∨ id = first + 1 + (2 : Nat) ∨ first + 4 ≤ id := by omega
  rcases this with rfl | rfl | rfl | rfl | high
  · rw [stage_8.function] at is; cases is; cases postulate
  · rw [← is_8, World.with_apart (by omega), World.with_apart (by omega), World.with_here] at is; cases is; cases postulate
  · rw [← is_8, World.with_apart (by omega), World.with_here] at is; cases is; cases postulate
  · rw [← is_8, World.with_here] at is; cases is; cases postulate
  · rw [← is_8, World.with_apart (by omega), World.with_apart (by omega), World.with_apart (by omega)] at is
    exact absurd ((beyond id high).symm.trans is) nofun
end Language.Kernel.Promised
#print axioms Language.Kernel.Promised.promised_laws_prove_yes_is_no
