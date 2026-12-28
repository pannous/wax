import re
p='wasm/forms.lean'; s=open(p).read()
i=s.index('/-- What a word\'s own operation gives'); j=s.index("/-- What the operations the slice uses compute;")
s=s[:i]+'''/-- A machine's own operations on the words of two ints, and where each is that of whole numbers. -/
def wordRows : List (String × (Int → Int → Option Int)) :=
  [("i64.add", fun a b => some (a + b)), ("i64.sub", fun a b => some (a - b)), ("i64.mul", fun a b => some (a * b)),
   ("i64.and", fun a b => some (bitsAnd a b)), ("i64.or", fun a b => some (bitsOr a b)), ("i64.xor", fun a b => some (bitsXor a b)),
   ("i64.shl", fun a n => if 0 ≤ n ∧ n < 64 then some (shifted a n) else none), ("i64.shr_s", fun a n => if 0 ≤ n ∧ n < 64 then some (shifted a (-n)) else none)]
def inWord (n : Int) : Bool := -2 ^ 62 ≤ n ∧ n < 2 ^ 62
/-- What such an operation gives: of operands and a result a word holds, the whole number; it asks for no room. -/
def worded (name : String) (a b : Int) : Outcome := match (wordRows.lookup name).map (· a b) with
  | some (some n) => if inWord a && inWord b && inWord n then .value (.int n) else .stuck pastWord
  | some none => .stuck pastWord
  | none => .stuck s!"the operation {name} on two ints"
theorem worded_called : called (worded name a b) = worded name a b := by
  unfold worded; split <;> try split
  all_goals rfl
'''+s[j:]
i=s.index('  | "i64.add", [.int a, .int b] => inWord'); j=s.index('  | "int.reinterpret_i64"')
s=s[:i]+s[j:]
a='''  | name, _ => .stuck s!"the operation {name} on these values"
'''
assert a in s
s=s.replace(a,'''  | name, [.int a, .int b] => worded name a b
'''+a)
open(p,'w').write(s)
