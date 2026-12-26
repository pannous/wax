#!/usr/bin/env python3
"""Puts bounded ints into the drafts: each edit replaces exactly one place or stops."""
import sys

EDITS = {
"calls.lean": [
("inductive Ty where | int |", "inductive Ty where | int | small (bits : Nat) |"),
("/-- `never`: the type of a form that ends without a value. -/", "/-- `small`: an int whose size needs at most this many bits; `never`: the type of a form that ends without a value. -/"),
("def Ty.size : Ty → Nat | .nothing | .never => 0 | _ => 1\n", """def Ty.size : Ty → Nat | .nothing | .never => 0 | _ => 1
/-- Every value of the one is one of the wider. -/
def Ty.fits : Ty → Ty → Prop
  | .small bits, .small more => bits ≤ more
  | .small _, .int => True
  | one, wider => one = wider
/-- The type of ints that hold this one's values. -/
def Ty.plain : Ty → Ty | .small _ => .int | type => type
theorem Ty.fits_plain (type : Ty) : type.fits type.plain := by cases type <;> simp [fits, plain]
/-- A number that is one of this type's values. -/
def Ty.has : Ty → Int → Prop | .int, _ => True | .small bits, n => n.natAbs < 2 ^ bits | _, _ => False
"""),
],
"standing.lean": [
("  | truth : Stands heap s .truth", "  | small : heap.holds s word n → n.natAbs < 2 ^ bits → Stands heap s (.small bits) (.int n) [int64 word]\n  | truth : Stands heap s .truth"),
("  | int holds => exact .int (later.2.1 _ _ holds)\n", "  | int holds => exact .int (later.2.1 _ _ holds)\n  | small holds few => exact .small (later.2.1 _ _ holds) few\n"),
("theorem lookup_filtered", """theorem Stands.fitted (h : Stands heap s type value vs) (fits : type.fits wider) : Stands heap s wider value vs := by
  cases h with
  | small holds few => cases wider <;> simp only [Ty.fits, reduceCtorEq] at fits; · exact .int holds
                       · exact .small holds (Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) fits))
  | _ => cases fits; constructor <;> assumption
theorem StandAll.fitted (h : StandAll heap s types values vs) {wider : Ty → Ty} (fits : ∀ type, type.fits (wider type)) : StandAll heap s (types.map wider) values vs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (one.fitted (fits _)) ih
/-- A value of a type that has numbers is one of them. -/
theorem Stands.number (h : Stands heap s type value vs) (some_number : type.has 0) : ∃ n word, value = .int n ∧ vs = [int64 word] ∧ heap.holds s word n ∧ type.has n := by
  cases h with
  | int holds => exact ⟨_, _, rfl, rfl, holds, trivial⟩
  | small holds few => exact ⟨_, _, rfl, rfl, holds, few⟩
  | _ => exact absurd some_number (by simp [Ty.has])
theorem Stands.of_number (has : Ty.has type n) (holds : heap.holds s word n) : Stands heap s type (.int n) [int64 word] := by
  cases type <;> first | exact .int holds | exact .small holds has | exact absurd has (by simp [Ty.has])
/-- With a number a type has every one that is no larger. -/
theorem Ty.has_less {type : Ty} (h : type.has n) (less : m.natAbs ≤ n.natAbs) : type.has m := by
  cases type <;> simp only [Ty.has] at h ⊢; omega

theorem lookup_filtered"""),
],
"patterns.lean": [
("  refusal : Option (List instr)\n  root", "  refusal : Option (List instr)\n  /-- How many bits the program's variables need at most, where that is known. -/\n  bounds : List (String × Nat)\n  root"),
],
"compiled.lean": [
("def Row.ty (row : Row) : Ty := if row.compares then .truth else .int\n", """def Row.ty (row : Row) : Ty := if row.compares then .truth else .int
/-- What the row's machine instruction alone gives of operands of these sizes, where no guard can fail. -/
def Row.bare (row : Row) (one other : Nat) : Option Ty := match row with
  | .sum | .difference => if max one other < 61 then some (.small (max one other + 1)) else none
  | .product => if one + other < 62 then some (.small (one + other)) else none
  | .quotient => none
  | .remainder => if max one other < 62 then some .int else none
  | _ => if max one other < 62 then some .truth else none
"""),
("def counting (slots : Slots) (key : String) (limit place : localidx) : Slots := (key, place, .int) :: (limitOf key, limit, .int) :: slots",
 "def counting (slots : Slots) (key : String) (limit place : localidx) (type : Ty) : Slots := (key, place, type) :: (limitOf key, limit, type) :: slots"),
("  | number : word.toBitVec.toInt = n → Small n → Compiled m size gives last labels slots [.number n] [.int] [.CONST (.I64 word)] slots\n",
 "  | number : word.toBitVec.toInt = n → Small n → n.natAbs < 2 ^ bits → Compiled m size gives last labels slots [.number n] [.small bits] [.CONST (.I64 word)] slots\n"
 "  /-- its values are also of any wider type -/\n"
 "  | fitted (wider : Ty → Ty) : (∀ type, type.fits (wider type)) → Compiled m size gives last labels slots forms types code after → Compiled m size gives last labels slots forms (types.map wider) code after\n"),
("[limit] [.int] one between → between.takes (limitOf key) limit_place size .int → Slots.takes ((limitOf key, limit_place, .int) :: between) key place size .int →",
 "[limit] [number] one between → number.has 0 → between.takes (limitOf key) limit_place size number → Slots.takes ((limitOf key, limit_place, number) :: between) key place size number →"),
("Compiled m size gives false (.round (counting between key limit_place place) :: .exit (counting between key limit_place place) true :: labels) (counting between key limit_place place) [body]",
 "Compiled m size gives false (.round (counting between key limit_place place number) :: .exit (counting between key limit_place place number) true :: labels) (counting between key limit_place place number) [body]"),
("  | equal : Compiled m", "  /-- a row whose operands are too small for a guard to fail -/\n  | bare : Compiled m size gives false labels slots forms [.small one, .small other] code after → rowOf operation = some row → row.bare one other = some type →\n      Compiled m size gives last labels slots [.prim operation forms] [type] (code ++ [row.machine]) after\n  | equal : Compiled m"),
('[.prim "list_count" [subject]] [.int]', '[.prim "list_count" [subject]] [.small 32]'),
("(one : slots.takes (limitOf key) limit size .int) (two : Slots.takes ((limitOf key, limit, .int) :: slots) key place size .int)",
 "(one : slots.takes (limitOf key) limit size type) (two : Slots.takes ((limitOf key, limit, type) :: slots) key place size type)"),
("(counting slots key limit place).lookup name", "(counting slots key limit place type).lookup name"),
("  | row _ _ _ _ _ _ _ ih => exact ih\n", "  | row _ _ _ _ _ _ _ ih | bare _ _ _ ih | fitted _ _ _ ih => exact ih\n"),
("  | count _ _ _ _ _ ih _ => exact ih", "  | count _ _ _ _ _ _ ih _ => exact ih"),
],
}

for file, edits in EDITS.items():
    text = open(file).read()
    for old, new in edits:
        if text.count(old) != 1:
            sys.exit(f"{file}: {text.count(old)} times: {old[:90]}")
        text = text.replace(old, new)
    open(file, "w").write(text)
