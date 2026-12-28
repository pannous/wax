def edit(path, pairs):
    text=open(path).read()
    for old,new in pairs:
        assert old in text,(path,old[:60]); text=text.replace(old,new)
    open(path,'w').write(text)
edit('wasm/accounts.lean',[('operation, Nat.not_le.mpr room]) (by simp))','operation, keeps, Nat.not_le.mpr low, room]) (by simp))')])
edit('wasm/terms.lean',[('{result : result}\n\n/-- A call of `level_same`','{result : result} {kept : List Int}\n\n/-- A call of `level_same`')])
edit('../../../test/wax/test_language_proof.sh',[('''int_of_is rests on Classical.choice, Quot.sound, propext"
''','''int_of_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints" "$(lean_modules carried)" \\
"'''+'\n'.join(f'carried_{n}_is rests on Classical.choice, Quot.sound, propext' for n in 'sum difference product quotient remainder below not_above above not_below'.split())+'''"
''')])
