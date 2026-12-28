/- A name is found among many by its place, not by comparing it with each before it. That no two functions of the exported
   program have one name is shown once, by the numbers their letters pack to. -/
import keys
import terms_forms
namespace Language.Forms
set_option maxRecDepth 100000
set_option profiler true

/-- Letters as one number. -/
def packed (letters : List Char) : Nat := letters.foldl (fun so_far letter => (so_far.mul 1114112).add letter.toNat) 0
/-- These numbers are the names, letter by letter. -/
def Packed (names : List String) (numbers : List Nat) : Prop := ∃ letters : List (List Char), names = letters.map String.ofList ∧ letters.map packed = numbers
def apart : List Nat → Bool
  | [] => true
  | first :: rest => rest.all (fun other => !first.beq other) && apart rest
theorem Packed.apart {names : List String} {numbers : List Nat} (are : Packed names numbers) (is : apart numbers = true) : names.Nodup := by
  obtain ⟨letters, rfl, rfl⟩ := are
  induction letters with
  | nil => exact .nil
  | cons one rest ih =>
    simp only [List.map_cons, Forms.apart, Bool.and_eq_true, List.all_map, List.all_eq_true] at is
    refine List.nodup_cons.mpr ⟨fun among => ?_, ih is.2⟩
    obtain ⟨other, at_, same⟩ := List.mem_map.mp among
    have := is.1 other at_
    rw [String.ofList_injective same] at this
    simp at this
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

def exported_letters : List (List Char) := letters_of% (exported.functions.map (·.key))
theorem exported_packed : Packed (exported.functions.map (·.key)) (exported_letters.map packed) := ⟨exported_letters, by computes, rfl⟩
theorem numbers_apart : apart (exported_letters.map packed) = true := by computes
theorem exported_apart : (exported.functions.map (·.key)).Nodup := exported_packed.apart numbers_apart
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
section
set_option profiler true
set_option profiler.threshold 20
example : exported.function (key% "judgement (Checker, Term) -> Checked") = some (function% "judgement (Checker, Term) -> Checked") := by known
example : ∃ f, exported.function (key% "judgement (Checker, Term) -> Checked") = some f := ⟨_, by known⟩
example : ["a", "bc", "d"].contains "bc" := by known
end
end Language.Forms
