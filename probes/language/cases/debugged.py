"""writes decoded_debug.lean: decoded.lean that also says at which form each refused function's reading stops"""
new = open('decoded.lean').read().split('\n')
old = open('decoded_debug.lean').read().split('\n')
i = next(k for k, l in enumerate(old) if l.startswith('def shortly'))
j = next(k for k in range(i, len(old)) if old[k].startswith('      | none => 0')) + 1
helper = '\n'.join(old[i:j])
helper = helper.replace("""    let r := (reads_one""", """    let r := match keeping m fuel forms code with
     | some (keep, form, _, inside, rest) => match (readsd m size gives fuel false (.arm :: labels) slots [form] inside).map plain with
      | some ([type], _, [.GLOBAL_SET held, .CONST (.I32 1), .GLOBAL_SET filled, .GLOBAL_GET again]) => if type = kept_type keep.value ∧ held = keep.held ∧ filled = keep.filled ∧ again = keep.held then some ([type], slots, rest) else none
      | _ => none
     | none => (reads_one""") if 'match keeping' not in helper else helper
check = next(l for l in old if '= 77777' in l)
at = next(k for k, l in enumerate(new) if 'let kept := entries.filter (Entry.right' in l)
start = max(k for k in range(at) if new[k].startswith(('def ', 'partial def ', '/--')) )
while not new[start].startswith('/--') and new[start-1].strip() and not new[start-1].startswith('def '): start -= 1
out = new[:start] + [helper] + new[start:at] + [check] + new[at:]
open('decoded_debug.lean', 'w').write('\n'.join(out))
