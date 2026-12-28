def sub(p,a,b):
    s=open(p).read(); assert s.count(a)==1,(p,s.count(a),a[:70]); open(p,'w').write(s.replace(a,b))
F='wasm/forms.lean'
sub(F,'''/-- What the operations the slice uses compute;''','''/-- The 64-bit word of an int is said to hold it where the int needs no more than 63 bits, its sign one of them. -/
def pastWord : String := "a number past a machine's word"
/-- What a word's own operation gives, which asks for no room: of operands and a result a word holds, this. -/
def inWord (a b n : Int) : Outcome := if (-2 ^ 62 ≤ a ∧ a < 2 ^ 62) ∧ (-2 ^ 62 ≤ b ∧ b < 2 ^ 62) ∧ (-2 ^ 62 ≤ n ∧ n < 2 ^ 62) then .value (.int n) else .stuck pastWord
/-- What the operations the slice uses compute;''')
sub(F,'''  | "ref.is_null", [a] => .value (.truth (a matches .nothing))
''','''  | "i64.add", [.int a, .int b] => inWord a b (a + b)
  | "i64.sub", [.int a, .int b] => inWord a b (a - b)
  | "i64.mul", [.int a, .int b] => inWord a b (a * b)
  | "i64.and", [.int a, .int b] => inWord a b (bitsAnd a b)
  | "i64.or", [.int a, .int b] => inWord a b (bitsOr a b)
  | "i64.xor", [.int a, .int b] => inWord a b (bitsXor a b)
  | "i64.shl", [.int a, .int n] => if 0 ≤ n ∧ n < 64 then inWord a n (shifted a n) else .stuck pastWord
  | "i64.shr_s", [.int a, .int n] => if 0 ≤ n ∧ n < 64 then inWord a n (shifted a (-n)) else .stuck pastWord
  | "int.reinterpret_i64", [.int a] => .value (.int a)
  | "ref.is_null", [a] => .value (.truth (a matches .nothing))
''')
sub(F,'''  | "array.get_u", [.text a, .int place] => place < 0 ∨ a.toUTF8.size ≤ place.toNat
''','')
sub(F,'''    | .value (.int n) => leastUnsaidBits ≤ n.natAbs.log2
''','''    | .value (.int n) => leastUnsaidBits ≤ n.natAbs.log2
    | .stuck why => why = pastText ∨ why = pastWord
''')
