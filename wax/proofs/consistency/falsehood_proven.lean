/- The rules as taken prove `∀ A: Prop, A`, in every world.

   `Fresh` lets a body be read with a variable that is in use already, so long as no variable the body names has a type that names it. It does
   not ask further: here the body `f(z)` names `f` and `z`, their types name `x` and `y`, and only the types of those name the variable `K`.
   So `K: Type` may be read again as `K: Prop`, and `x, y: K`, two values of any type, become two proofs of one proposition, equal by `proofs`. -/
import rules_taken
namespace Language.Kernel

def Term.prop : Term := .sort .zero
def Term.type : Term := .sort (.successor .zero)
/-- `∀ A: Prop, A → A`, and its proof. -/
def truth : Term := .pi .prop (.pi (.bound 0) (.bound 1))
def truth_proof : Term := .lambda .prop (.lambda (.bound 0) (.bound 0))
/-- The proposition itself, as a function on propositions. -/
def itself : Term := .lambda .prop (.bound 0)

/- The variables in use: `K: Type`, `x: K`, `y: K`, `P: K → Prop`, `z: P(x)`, `f: P(y) → falsehood`. -/
def K : Term := .free 1
def x : Term := .free 2
def y : Term := .free 3
def P : Term := .free 4
def z : Term := .free 5
def f : Term := .free 6
def one : Hypotheses := Hypotheses.with Hypotheses.none 1 .type
def two : Hypotheses := one.with 2 K
def three : Hypotheses := two.with 3 K
def four : Hypotheses := three.with 4 (.pi K .prop)
def five : Hypotheses := four.with 5 (.apply P x)
def six : Hypotheses := five.with 6 (.pi (.apply P y) falsehood)
/-- The same variables, `K` now a proposition. -/
def again : Hypotheses := six.with 1 .prop

/-- Whether a body may be read with this variable, as `Fresh` asks it of one term. -/
def fresh (hypotheses : Hypotheses) (key : Int) (domain body : Term) : Bool :=
  !domain.frees.contains key && !body.frees.contains key && body.frees.all fun other => ((hypotheses other).map fun held => !held.frees.contains key).getD false
theorem fresh_is {hypotheses : Hypotheses} {key : Int} {domain body : Term} (h : fresh hypotheses key domain body = true) : Fresh hypotheses key domain [body] := by
  simp only [fresh, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨own, unnamed⟩, typed⟩ := h
  refine ⟨own, fun term among => List.mem_singleton.mp among ▸ unnamed, fun term among other named => ?_⟩
  cases List.mem_singleton.mp among
  have := typed other named
  cases held : hypotheses other with
  | none => simp [held] at this
  | some type => exact ⟨type, rfl, by simpa [held] using this⟩

variable {world : World}

/-- With `K` a proposition its two values are equal. -/
theorem values_equal : Equal world again x y :=
  .proofs (type := K) (type' := K) (.is (.free rfl) (.here _) fun _ => rfl) (.free rfl) (.free rfl) (.here _)
theorem collapsed : Typed world again (.apply f z) falsehood :=
  .apply (domain := .apply P y) (body := falsehood) (.free rfl) (.here _) (fun _ among => .named among) (.free rfl) (.apply (.here _) values_equal)

/-! ### The proof without a variable -/

/-- The term as a function of this variable. -/
def Term.over (body : Term) (key : Int) (domain : Term) : Term := .lambda domain (body.enclosed key false 0)
/-- `(λ(K: Prop). f(z))(falsehood)`: `K` is a type again around it. -/
def core : Term := .apply (.lambda .prop (.apply f z)) falsehood
def core_6 : Term := core.over 6 (.pi (.apply P y) falsehood)
def core_5 : Term := core_6.over 5 (.apply P x)
def core_4 : Term := core_5.over 4 (.pi K .prop)
def core_3 : Term := core_4.over 3 K
def core_2 : Term := core_3.over 2 K
/-- `λ(K: Type)(x y: K)(P: K → Prop)(z: P(x))(f: P(y) → falsehood). (λ(K: Prop). f(z))(falsehood)` -/
def core_1 : Term := core_2.over 1 .type
/-- `λ(w: itself(falsehood)). w` -/
def kept : Term := .lambda (.apply itself falsehood) (.bound 0)
/-- Of the type `Prop` with its values `truth` and `falsehood`, which are not equal. -/
def proof : Term := core_1.applied [.prop, truth, falsehood, itself, truth_proof, kept]

theorem falsehood_typed {hypotheses : Hypotheses} : Typed world hypotheses falsehood .prop :=
  .pi (key := 1) .sort (.here _) (fresh_is rfl) (.free rfl) (.here _) fun _ => rfl
theorem truth_typed {hypotheses : Hypotheses} : Typed world hypotheses truth .prop :=
  .pi (key := 1) .sort (.here _) (fresh_is rfl) (.pi (key := 2) (level'' := .zero) (.free rfl) (.here _) (fresh_is rfl) (.free rfl) (.here _) fun _ => rfl) (.here _) fun _ => rfl
theorem truth_proven {hypotheses : Hypotheses} : Typed world hypotheses truth_proof truth :=
  .lambda (key := 1) (type := .pi (.free 1) (.free 1)) .sort (.here _) (fresh_is rfl) (.lambda (key := 2) (type := .free 1) (.free rfl) (.here _) (fresh_is rfl) (.free rfl))
theorem itself_typed {hypotheses : Hypotheses} : Typed world hypotheses itself (.pi .prop .prop) :=
  .lambda (key := 1) (type := .prop) .sort (.here _) (fresh_is rfl) (.free rfl)
theorem itself_is {hypotheses : Hypotheses} {of : Term} (closed : of.frees = []) : Equal world hypotheses (.apply itself of) of :=
  .computed (next := of) (by simp [closed]) .beta (.here _)
/-- A function applied to a value of a type equal to its domain. -/
theorem Typed.applied {hypotheses : Hypotheses} {function domain body argument given : Term} (typed : Typed world hypotheses function (.pi domain body)) (value : Typed world hypotheses argument given)
    (equal : Equal world hypotheses given domain) : Typed world hypotheses (.apply function argument) (body.placed [argument] 0) :=
  .apply typed (.here _) (fun _ among => .named among) value equal

theorem core_typed : Typed world six core falsehood :=
  Typed.applied (body := falsehood) (.lambda (key := 1) (type := falsehood) .sort (.here _) (fresh_is rfl) collapsed) falsehood_typed (.here _)
/-- A proposition about a value of `K`. -/
theorem about {hypotheses : Hypotheses} {value : Term} (rule : hypotheses 4 = some (.pi K .prop)) (typed : Typed world hypotheses value K) : Typed world hypotheses (.apply P value) .prop :=
  Typed.applied (body := .prop) (.free rule) typed (.here _)
def type_6 : Term := .pi (.pi (.apply P y) falsehood) falsehood
def type_5 : Term := .pi (.apply P x) (type_6.enclosed 5 false 0)
def type_4 : Term := .pi (.pi K .prop) (type_5.enclosed 4 false 0)
def type_3 : Term := .pi K (type_4.enclosed 3 false 0)
def type_2 : Term := .pi K (type_3.enclosed 2 false 0)
def type_1 : Term := .pi .type (type_2.enclosed 1 false 0)
theorem core_6_typed : Typed world five core_6 type_6 :=
  .lambda (key := 6) (type := falsehood) (.pi (key := 7) (level'' := .zero) (about rfl (.free rfl)) (.here _) (fresh_is rfl) falsehood_typed (.here _) fun _ => rfl) (.here _) (fresh_is rfl) core_typed
theorem core_5_typed : Typed world four core_5 type_5 := .lambda (key := 5) (type := type_6) (about rfl (.free rfl)) (.here _) (fresh_is rfl) core_6_typed
theorem core_4_typed : Typed world three core_4 type_4 :=
  .lambda (key := 4) (type := type_5) (.pi (key := 7) (.free rfl) (.here _) (fresh_is rfl) .sort (.here _) fun _ => rfl) (.here _) (fresh_is rfl) core_5_typed
theorem core_3_typed : Typed world two core_3 type_3 := .lambda (key := 3) (type := type_4) (.free rfl) (.here _) (fresh_is rfl) core_4_typed
theorem core_2_typed : Typed world one core_2 type_2 := .lambda (key := 2) (type := type_3) (.free rfl) (.here _) (fresh_is rfl) core_3_typed
theorem core_1_typed : Typed world .none core_1 type_1 := .lambda (key := 1) (type := type_2) .sort (.here _) (fresh_is rfl) core_2_typed

theorem kept_typed {hypotheses : Hypotheses} : Typed world hypotheses kept (.pi (.apply itself falsehood) (.apply itself falsehood)) :=
  .lambda (key := 1) (type := .apply itself falsehood) (Typed.applied (body := .prop) itself_typed falsehood_typed (.here _)) (.here _) (fresh_is rfl) (.free rfl)
theorem kept_fits : Equal world .none (.pi (.apply itself falsehood) (.apply itself falsehood)) (.pi (.apply itself falsehood) falsehood) :=
  .pi (key := 1) (.here _) ⟨by decide, by decide, by decide⟩ (itself_is rfl)

/-- In every world, with no variable supposed, the rules prove `∀ A: Prop, A`. -/
theorem falsehood_proven (world : World) : Typed world .none proof falsehood :=
  Typed.applied (body := falsehood) (Typed.applied (Typed.applied (Typed.applied (Typed.applied (Typed.applied core_1_typed .sort (.here _)) truth_typed (.here _)) falsehood_typed (.here _)) itself_typed (.here _))
    truth_proven (.turned (itself_is rfl))) kept_typed kept_fits
#print axioms falsehood_proven
end Language.Kernel
