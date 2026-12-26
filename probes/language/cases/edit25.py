exec(open("../edit5.py").read().split('edit("calls"')[0])
p=Path("crossing.lean"); t=p.read_text()
t=t.replace("= 4 by simp; omega] at this","= 4 by rw [List.length_take, List.length_drop]; omega] at this").replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right").replace("if_true","ite_true")
p.write_text(t)
p=Path("memory.lean"); t=p.read_text()
i=t.rindex("end Language.Wasm")
t=t[:i]+'''
/-! ### Calls of the host's -/

/-- A call of a function no module wrote is one the host answers. -/
theorem host_ends {store : store} {own : frame} (found : store.FUNCS[address]? = some callee) (code : callee.CODE = .host ())
    (h : Within d (store, own) (below ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome) :
    ∃ under held between given, below ++ [.REF_FUNC_ADDR address] = under ++ held ∧ HostCall ((store, own), held ++ [.CALL_REF type]) (between, given) ∧ Within d between under (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, call | ⟨rfl, none | ⟨values, address', callee', takes', gives', place, locals', code', found', type, body, size', rfl, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
  · exact ⟨under, held, between, given, shape, call, h⟩
  · obtain ⟨rfl, rfl⟩ := none
    cases (List.append_inj' shape rfl).2
  · rw [← List.append_assoc] at shape
    cases (List.append_inj' shape rfl).2
    cases found.symm.trans found'
    cases code.symm.trans body

/-- What a list of buffers names is a matter of the memory alone. -/
theorem named_as {one other : World} (same : one.memory = other.memory) : ∀ {count buffers : Nat}, one.named buffers count = other.named buffers count
  | 0, _ => rfl
  | count + 1, _ => by simp only [World.named, World.word, World.bytes, same, named_as same (count := count)]
/-- So a write does the same whatever was seen before, but for the host's answer. -/
theorem write_as {one other : World} (same : one.memory = other.memory) (answer : one.answers one.seen.length = other.answers other.seen.length) (writes : one.write file buffers count moved = some (after, error)) :
    ∃ event, after = { one with memory := after.memory, seen := one.seen ++ [event] } ∧ after.memory.length = one.memory.length ∧
      other.write file buffers count moved = some ({ other with memory := after.memory, seen := other.seen ++ [event] }, error) := by
  simp only [World.write, World.put, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at writes
  obtain ⟨bytes, named, _, ⟨fits, rfl⟩, rfl, rfl⟩ := writes
  refine ⟨_, rfl, by simp at fits ⊢; omega, ?_⟩
  simp only [World.write, World.put, ← named_as same, named, ← answer, ← same, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_eq_left fits]

theorem write_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (known : m.FUNCS[x.toNat]? = some address)
    (named : Hosted.function address = some "fd_write") (found : s.FUNCS[address]? = some callee) (code : callee.CODE = .host ()) (writes : world.write file buffers.toNat count.toNat moved.toNat = some (world', error))
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 moved) :: number (.I32 count) :: number (.I32 buffers) :: number (.I32 file) :: stack)) (.CALL x :: rest) after outcome) :
    ∃ memories more, Outside place start { s with MEMS := memories, DATAS := s.DATAS ++ more } world' ∧
      Within d ({ s with MEMS := memories, DATAS := s.DATAS ++ more }, ⟨locals, m⟩) (pushed (number (.I32 error) :: stack)) rest after outcome := by
  obtain ⟨_, h⟩ := call_reference known h
  obtain ⟨under, held, between, given, shape, call, h⟩ := host_ends found code h
  generalize same : held ++ [instr.CALL_REF _] = instructions at call
  cases call with
  | exit host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_] [_]] at shape
    cases (List.append_inj' shape rfl).2
    cases named.symm.trans host.1
  | write host at_memory' there' writes' =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_, _, _, _] [_]] at shape
    obtain ⟨shape, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    simp only [pushed_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at shape
    obtain ⟨rfl, same_arguments⟩ := List.append_inj' (t₁ := [_, _, _, _]) (t₂ := [_, _, _, _]) shape rfl
    cases same_arguments
    obtain ⟨⟨kept, pages, there, holds, word, size, few⟩, seen, answers⟩ := outside
    cases at_memory.symm.trans at_memory'
    cases there.symm.trans there'
    have inside := (Array.getElem?_eq_some_iff.mp there).1
    have count : s.DATAS.size = start.size + world.seen.length := by rw [seen]; simp
    obtain ⟨event, is, length, alike⟩ := write_as (other := { memory := kept.BYTES.data.toList, answers := fun _ => Hosted.answers s.DATAS.size }) holds.symm (by rw [answers, count]) writes
    cases alike.symm.trans writes'
    refine ⟨_, _, ⟨⟨⟨kept.TYPE, ⟨world'.memory.toArray⟩⟩, pages, by rw [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt inside, rfl, word, ?_, few⟩, ?_, ?_⟩, one_more h⟩
    · rw [← size]; show world'.memory.toArray.size = kept.BYTES.data.size; rw [List.size_toArray, length, ← holds]; rfl
    · rw [is, seen]; simp
    · rw [is]; exact answers

theorem exit_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (known : m.FUNCS[x.toNat]? = some address)
    (named : Hosted.function address = some "proc_exit") (found : s.FUNCS[address]? = some callee) (code : callee.CODE = .host ())
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 status) :: stack)) (.CALL x :: rest) after outcome) :
    ∃ more, Outside place start { s with DATAS := s.DATAS ++ more } (world.exit status) ∧ after = ({ s with DATAS := s.DATAS ++ more }, ⟨locals, m⟩) ∧ outcome = .trap := by
  obtain ⟨_, h⟩ := call_reference known h
  obtain ⟨under, held, between, given, shape, call, h⟩ := host_ends found code h
  generalize same : held ++ [instr.CALL_REF _] = instructions at call
  cases call with
  | write host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_, _, _, _] [_]] at shape
    cases (List.append_inj' shape rfl).2
    cases named.symm.trans host.1
  | exit host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_] [_], pushed_cons] at shape
    obtain ⟨shape, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    cases (List.append_inj' shape rfl).2
    exact ⟨_, ⟨outside.held, by rw [outside.seen]; simp [World.exit], outside.answers⟩, ends_trap h⟩
end Language.Wasm
'''
p.write_text(t)
