/- A name is found among many by its place, not by comparing it with each before it. That no two functions of the exported
   program have one name is shown once, by the numbers their letters pack to. -/
import keys
import terms_forms
namespace Language.Forms
set_option maxRecDepth 100000

/-- Letters as one number. -/
def packed (letters : List Char) : Nat := letters.foldl (fun so_far letter => (so_far.mul 1114112).add letter.toNat) 0
/-- These numbers are the names, letter by letter. -/
def Packed (names : List String) (numbers : List Nat) : Prop := ∃ letters : List (List Char), names = letters.map String.ofList ∧ letters.map packed = numbers
/-- Each number leaves a rest none before it left: the rests left so far are the bits of one number. -/
def scattered (by_ : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | seen, first :: rest => ((seen.shiftRight (first.mod by_)).land 1).beq 0 && scattered by_ (seen.lor (Nat.shiftLeft 1 (first.mod by_))) rest
theorem scattered_apart {by_ : Nat} : ∀ {numbers : List Nat} {seen : Nat}, scattered by_ seen numbers = true → numbers.Nodup ∧ ∀ number ∈ numbers, seen.testBit (number % by_) = false
  | [], _, _ => ⟨.nil, by simp⟩
  | first :: rest, seen, is => by
    simp only [scattered, Bool.and_eq_true] at is
    obtain ⟨single, later⟩ := scattered_apart is.2
    have clear : seen.testBit (first % by_) = false := by
      have := Nat.eq_of_beq_eq_true is.1
      simp only [Nat.testBit, bne_eq_false_iff_eq]
      exact (Nat.and_comm _ _).trans this
    have both : ∀ number ∈ rest, seen.testBit (number % by_) = false ∧ first % by_ ≠ number % by_ := fun number among => by
      have := later number among
      rw [show seen.lor (Nat.shiftLeft 1 (first.mod by_)) = seen ||| 2 ^ (first % by_) from congrArg (seen ||| ·) (Nat.one_shiftLeft _), Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff] at this
      exact ⟨this.1, by simpa using this.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun among => (both first among).2 rfl, single⟩, fun number among => ?_⟩
    rcases List.mem_cons.mp among with rfl | among
    · exact clear
    · exact (both number among).1
theorem Packed.apart {names : List String} {numbers : List Nat} (are : Packed names numbers) (is : numbers.Nodup) : names.Nodup := by
  obtain ⟨letters, rfl, rfl⟩ := are
  refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ((List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp is)).imp fun differ same => differ (congrArg packed (String.ofList_injective same))))
/-- A name whose number is not among these is none of the names. -/
theorem Packed.outside {names : List String} {numbers : List Nat} (are : Packed names numbers) {key : String} (letters : List Char) (is : String.ofList letters = key) (no : numbers.all (fun number => !number.beq (packed letters)) = true) : names.contains key = false := by
  obtain ⟨others, rfl, rfl⟩ := are
  subst is
  simp only [List.all_map, List.all_eq_true] at no
  simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
  intro other at_ same
  have := no other at_
  rw [String.ofList_injective same] at this
  simp at this
theorem within {names : List String} {key : String} (place : Nat) (is : names[place]? = some key) : names.contains key = true := by simpa using List.mem_of_getElem? is

open Lean Elab Term Meta in
def namesOf (names : TSyntax `term) : TermElabM (List String) := do
  let names ← elabTermEnsuringType names (toTypeExpr (List String))
  synthesizeSyntheticMVarsNoPostponing
  unsafe evalExpr (List String) (toTypeExpr (List String)) (← instantiateMVars names)
open Lean Elab Term in
/-- The letters of these names, and the numbers they pack to. -/
elab "letters_of% " names:term : term => return toExpr ((← namesOf names).map (·.toList))
open Lean Elab Term in
elab "numbers_of% " names:term : term => do
  let nat := Lean.mkConst ``Nat
  return (← namesOf names).foldr (fun name rest => mkApp3 (Lean.mkConst ``List.cons [0]) nat (mkRawNatLit (packed name.toList)) rest) (mkApp (Lean.mkConst ``List.nil [0]) nat)

open Lean Elab Term in
/-- The least number, from a start that makes the search short, by which the numbers of these names leave rests all apart. -/
elab "scatter_of% " names:term : term => do
  let numbers := (← namesOf names).map (packed ·.toList)
  let mut by_ := numbers.length * numbers.length / 8 + 1
  while (numbers.foldl (fun (rests : Std.HashSet Nat) number => rests.insert (number % by_)) {}).size < numbers.length do by_ := by_ + 1
  return mkRawNatLit by_

noncomputable def exported_letters : List (List Char) := letters_of% (exported.functions.map (·.key))
theorem exported_packed : Packed (exported.functions.map (·.key)) (exported_letters.map packed) := ⟨exported_letters, by computes, rfl⟩
theorem numbers_apart : scattered (scatter_of% (exported.functions.map (·.key))) 0 (exported_letters.map packed) = true := by computes
theorem exported_apart : (exported.functions.map (·.key)).Nodup := exported_packed.apart (scattered_apart numbers_apart).1
theorem found_among {functions : List Function} {function : Function} (single : (functions.map (·.key)).Nodup) : ∀ place : Nat, functions[place]? = some function → functions.find? (·.key == function.key) = some function := by
  induction functions with
  | nil => exact fun _ is => by simp at is
  | cons first rest ih =>
    intro place is
    rcases place with _ | place
    · obtain rfl : first = function := by simpa using is
      simp
    · have is : rest[place]? = some function := by simpa using is
      have single := List.nodup_cons.mp single
      have differ : ¬ first.key = function.key := fun same => single.1 (by show first.key ∈ _; rw [same]; exact List.mem_map_of_mem (List.mem_of_getElem? is))
      rw [List.find?_cons_of_neg (by simpa using differ)]
      exact ih single.2 place is
theorem found_at {function : Function} (place : Nat) (is : exported.functions[place]? = some function) : exported.function function.key = some function := found_among exported_apart place is

open Lean Elab Tactic Meta in
/-- What stands in the exported program, or in a list of names, shown by its place there: a function by its name, or that a name is among them. -/
elab "known" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, asked, answer) := type.eq? | throwError "no equation"
  let nameOf (key : Expr) : MetaM String := do
    let .lit (.strVal name) ← whnfR key | throwError "no name {key}"
    return name
  let placed (proof : Expr) : MetaM Unit := do goal.assign (mkExpectedPropHint proof type)
  match asked.getAppFnArgs with
  | (``Program.function, #[_, key]) =>
    let name ← nameOf key
    let functions := (← exportedProgram).functions
    let some place := functions.findIdx? (·.key == name) | throwError "no function {name}"
    let some found := functions[place]? | throwError "no function {name}"
    let function := toExpr found
    if answer.hasExprMVar then unless ← isDefEq answer (← mkSome (mkConst ``Function) function) do throwError "another function"
    placed (mkAppN (mkConst ``found_at) #[function, toExpr place, ← mkEqRefl (← mkSome (mkConst ``Function) function)])
  | (``List.contains, #[_, _, names, key]) =>
    let name ← nameOf key
    let some place := (← unsafe evalExpr (List String) (toTypeExpr (List String)) names).idxOf? name | throwError "{name} is not among them"
    placed (mkAppN (mkConst ``within) #[names, key, toExpr place, ← mkEqRefl (← mkSome (toTypeExpr String) key)])
  | _ => throwError "neither a function of the program nor a name among others"
end Language.Forms
