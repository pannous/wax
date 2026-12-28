p='knot/finding.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
i=t.index('/-- The cases of one type. -/'); j=t.index('  · rintro less_ low out results item types1 ⟨locals, _, _, _⟩ at_item h1 rfl rfl grown sees told\n')
t=t[:i]+'''/-- The cases of the type at one place. -/
theorem type_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b q of : Nat} {fields unnested : List (String × Value)} {held : List (Nat × Object)} {block : WrittenBlock} {type : WrittenType} {w : Value} {state : State}
    (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared) (checks : Checks s frame ((s.by held).seen state.objects) fields)
    (block_is : fields.lookup "block" = some w) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested)) (plain_is : unnested.lookup "block" = some w) (written : Writes ((s.by held).seen state.objects) block w)
    (type_at : block.types[of]? = some type) (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (fits : ∀ case ∈ type.cases, Fit world types 0 case) :
    Calls (checking depth) type_checked% [.int (of + 1)] state (ComesBeside world types s held state fun types' objects value => ∃ found, TypeHolds world frame of type found types' objects value) [(check% "plain", .object q), (check% "b", .object b)] := by
  obtain ⟨_, _, _, rfl, block_there, _, family_items, rfl, families_there, -, families_each⟩ := id written
  obtain ⟨item, item_is, address, name, x, _, rfl, there, hx, list, items, rfl, listed, long, each⟩ := families_each of type type_at
  refine Calls.right (function := function% "λ (fn λ<Unnested, BlockCheck>, int) -> list<CaseFacts>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fun name locals => part_is (hide_sees plain_there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, plain_is, fun name locals => part_is (hide_sees block_there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees families_there (by nofun))
  rintro _ _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((of : Int) + 1 - 1).toNat = of by omega] at item_at
  cases item_is.symm.trans item_at
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  refine (cases_checked (depth := depth) (state := State.mk _ _ _ _) (Found type.cases (CaseHolds world frame of)) (Found.lasts (holds := CaseHolds world frame of) CaseHolds.later) (by exact h) (by exact listed) ⟨[], rfl, by simp⟩ ?_).ends_so ?_
'''+t[j:]
sub('(names.idxOf of)','of')
sub('"λ (fn λ<BlockCheck, BlockType>, WrittenCase) -> CaseFacts"','"λ (fn λ<BlockCheck, int>, WrittenCase) -> CaseFacts"')
sub('''    straight [fun name locals => part_is (hide_sees (sees there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
''','    straight []\n')
sub('block_is (by exact named.seen sees) among_ (fun key','block_is (by exact written.seen sees) (fun key')
sub('''theorem types_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b : Nat} {fields : List (String × Value)} {held : List (Nat × Object)} {names : List String} {block : WrittenBlock} {list w : Value} {state : State}''',
'''theorem types_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b q list : Nat} {fields unnested : List (String × Value)} {held : List (Nat × Object)} {block : WrittenBlock} {w : Value} {state : State}''')
i=t.index('    (block_is : fields.lookup "block" = some w) (named :',t.index('theorem types_checked_goes'))
j=t.index('  · rintro types1 objects1 value - - ⟨out, results, rfl, out_there, count, found, long_, each_⟩')
t=t[:i]+'''    (block_is : fields.lookup "block" = some w) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested)) (plain_is : unnested.lookup "block" = some w) (written : Writes ((s.by held).seen state.objects) block w)
    (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 block.types.length))) (fits : ∀ type ∈ block.types, ∀ case ∈ type.cases, Fit world types 0 case) :
    Calls (checking depth) (key% "map (list<int>, (int) -> list<CaseFacts>) -> list<list<CaseFacts>>") [.object list, .function type_checked% [(check% "plain", .object q), (check% "b", .object b)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ found, Each objects (Each objects (FindsCase objects)) found value ∧ BlockHolds world frame block found (typedBy types')) := by
  have long : (ints 1 block.types.length).length = block.types.length := by simp [ints]
  refine (families_checked (depth := depth) (Found block.types (TypeHolds world frame)) (Found.lasts (holds := TypeHolds world frame) TypeHolds.later) h listed ⟨[], rfl, by simp⟩ ?_).beside_so ?_
  · intro less_ low out results item types1 now at_item h1 globals_ world_ grown sees told
    have few : results.length < block.types.length := by have := (List.getElem?_eq_some_iff.mp at_item).1; omega
    have type_is := List.getElem?_eq_getElem few
    generalize block.types[results.length] = type at type_is
    obtain rfl : Value.int (results.length + 1) = item := by
      simp only [ints, List.getElem?_map, List.getElem?_range few, Option.map_some, Option.some.injEq] at at_item
      rw [← at_item, Int.add_comm]
    have extends_ : Later (typedBy types) (typedBy types1) := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _
    have fits := fits type (List.mem_of_getElem? type_is)
    refine (type_checked_goes less_ (less.under (by omega)) h1 (List.mem_cons_of_mem _ at_) (globals_.trans shares) (checks.seen sees) block_is (sees plain_there (by nofun)) plain_is (written.seen sees) type_is (fun key is => let ⟨type, is⟩ := known key is; ⟨type, extends_ is⟩) apart
      fun case is => by obtain ⟨_, rfl⟩ := grown; exact (fits case is).later _).beside_so fun types2 objects2 value more2 sees2 is => ?_
    obtain ⟨found, holds⟩ := is
    exact told.next (Found.lasts (holds := TypeHolds world frame) TypeHolds.later) more2 sees2 type_is holds
'''+t[j:]
open(p,'w').write(t)
