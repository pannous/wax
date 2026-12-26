from edit import edits
edits("wasm/checks.lean",
("match slots.lookup key with","match slots.lookup (.own key) with"),
("(after.lookup key = none ∨ after.lookup key = some (place, type))","(after.lookup (.own key) = none ∨ after.lookup (.own key) = some (place, type))"),
("""(member : (key, signature, f) ∈ entries) (undefined : program.function key = none) :
""","""(member : (key, signature, f) ∈ entries) (one : key ∈ [itemRead, itemAdded, itemSet, listOwned]) :
"""),
("""callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length := by
  simp only [compiles, Bool.and_eq_true] at check
  have right := List.all_eq_true.mp check.2 _ member
  simp only [Entry.right, undefined] at right
  exact ⟨right, installed _ _ _ member⟩""","""callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length := by
  obtain ⟨undefined, unkept⟩ := undefined_helpers check _ one
  simp only [compiles, Bool.and_eq_true] at check
  have right := List.all_eq_true.mp check.1.2 _ member
  have apart : key ≠ handing := by rintro rfl; revert one; decide
  simp only [Entry.right, undefined, unkept, apart, or_self, Bool.false_eq_true, if_false] at right
  obtain ⟨address, callee, takes, gives, a, b, c, d, e, f, g, _⟩ := installed _ _ _ member
  exact ⟨right, address, callee, takes, gives, a, b, c, d, e, f, g⟩"""),
("(serves : heap.Serves m places) (undefined : program.function listOwned = none)\n","(serves : heap.Serves m places)\n"),
("helps_known check installed member undefined","helps_known check installed member (by simp)"),
("""    (undefined : ∀ key ∈ [itemRead, itemAdded, itemSet, listOwned], program.function key = none)
""",""),
("helps_known check installed member (undefined _ (by rcases one with rfl | rfl | rfl <;> simp))","helps_known check installed member (by rcases one with rfl | rfl | rfl <;> simp)"),
("owns_known check installed serves (undefined _ (by simp)) known owner","owns_known check installed serves known owner"),
("apart_tags check.1.2 one other same","apart_tags check.1.1.2 one other same"),
("helps_operates check installed serves (undefined_helpers check) member","helps_operates check installed serves member"),
("""    have member := found_in found
    simp only [compiles, Bool.and_eq_true] at check
    have right := List.all_eq_true.mp check.2 _ member
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count⟩ := installed _ _ _ member
    simp only [Entry.right] at right
    split at right
    · next none => rw [none] at defined'; cases defined'
""","""    have member := found_in found
    simp only [compiles, Bool.and_eq_true] at check
    have right := List.all_eq_true.mp check.1.2 _ member
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count, _⟩ := installed _ _ _ member
    simp only [Entry.right] at right
    split at right
    · next other =>
      rcases other with rfl | kept
      · exact absurd defined'.1 (by simp [check.1.1.1.2])
      · rw [defined'.2] at kept; cases kept
    split at right
    · next none => rw [none] at defined'; simp at defined'
"""),
("(fun key => (program.function key).isNone && !places.keeping key) &&","(fun key => (program.function key).isNone && !places.keeping key) && (program.function handing).isNone &&"),
("check.1.1.1 key member","check.1.1.1.1 key member"),
)
s=open("wasm/checks.lean").read()
old="by rw [count]; exact .fitted _ Ty.fits_plain compiled⟩\n"
assert s.count(old)==1
s=s.replace(old,old+"""  applied key made known := by
    rw [show (moduleOf program places entries).closures = places.closures from rfl] at known
    have right := check
    simp only [compiles, Bool.and_eq_true] at right
    replace right := List.all_eq_true.mp right.2 _ (lookup_mem known)
    simp only [Closure.right] at right
    split at right <;> try cases right
    next kind x is_kind in_table =>
    split at right <;> try cases right
    next name signature f adapter =>
    have is := List.find?_some adapter
    simp only [decide_eq_true_eq] at is
    obtain ⟨rfl, rfl⟩ := is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at right
    obtain ⟨⟨typed, takes_count, gives_is, some_values, few, no_locals⟩, right⟩ := right
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count, type_known⟩ := installed _ _ _ (List.mem_of_find?_eq_some adapter)
    obtain ⟨type', is_type, valid⟩ := serves.kinds _ _ is_kind
    rw [typed] at type_known
    cases type_known.symm.trans is_type
    refine ⟨kind, _, address, callee, f.typeidx_, takes, given, is_kind, in_table, at_address, found, home, type_known, valid, type, by omega, by rw [size, gives_is], some_values, few, ?_⟩
    split at right <;> try cases right
    · next own _ _ none_kept is_own defined =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at right
      rw [none_kept]
      refine ⟨own, ?_, right.1.1, right.1.2, by rw [code, ← all_alike_is right.2, ← no_locals]⟩
      simp [moduleOf, defined, is_own, Places.keeping, known, none_kept]
    · next inner own g body kept is_own defined =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at right
      obtain ⟨⟨same, own_count, own_gives, parameters, sizes, small, apart, inside⟩, right⟩ := right
      split at right <;> try cases right
      next left =>
      split at right <;> try cases right
      next read =>
      simp only [decide_eq_true_eq] at right
      obtain ⟨used, is, compiled⟩ := reads_compiled _ read
      rw [List.append_nil] at is; subst is
      obtain ⟨address', callee', takes', given', at_address', found', code', home', type', size', count', _⟩ := installed _ _ _ (found_in is_own)
      rw [kept]
      exact ⟨own.place, address', callee', body, g.typeidx_, takes', given', _, g.locals, _, by rw [code, ← all_alike_is same, ← no_locals], at_address', found', home', type', by omega, by rw [size', own_gives],
        by rw [code', ← after_code_is left], defined, parameters, sizes, small, apart, by rw [count']; exact inside, _, _, right, by rw [count']; exact .fitted _ Ty.fits_plain compiled⟩
""")
open("wasm/checks.lean","w").write(s)
