from edit import edits
edits("wasm/checks.lean",
("""    · split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> cases h
        next is =>
        subst is
""","""    · split at h <;> try cases h
      next known closing based =>
      split at h <;> try cases h
      · next head none_kept =>
        split at h <;> cases h
        next is =>
        obtain ⟨rfl, rfl⟩ := is
        rw [after_code_is head]
        exact ⟨table_place _ _ ++ [_, _], by simp, .plain known none_kept closing based⟩
      · next head kept =>
        split at h <;> try cases h
        next taken =>
        split at h <;> try cases h
        next tail =>
        split at h <;> cases h
        next is =>
        subst is
        rw [after_code_is head, after_code_is tail]
        exact ⟨table_place _ _ ++ (_ ++ [_, _]), by simp, .closure known kept closing based taken⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next known closing =>
      split at h <;> try cases h
      next is =>
      obtain ⟨rfl, rfl, unused, inside, fresh⟩ := is
      split at h <;> try cases h
      next given =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      obtain ⟨used, rfl, compiled⟩ := ih given
      exact ⟨first ++ .LOCAL_SET _ :: .LOCAL_GET _ :: .STRUCT_GET none _ 1 :: (used ++ [_, _, _]), by simp, .apply first_is known closing unused inside fresh compiled⟩
    · split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> cases h
        next is =>
        subst is
"""),
("""def moduleOf (program : Program) (places : Places) (entries : List Entry) : Module where
  toPlaces := places
  functions key := if (program.function key).isSome then""","""/-- What stands in the table for a function used as a value: no function of the forms, but one that hands its parameters on. -/
abbrev handing : String := "handing"
/-- A function that keeps variables is only ever a value. -/
def Places.keeping (places : Places) (key : String) : Bool := match places.closures.lookup key with | some made => made.kept.isSome | none => false

def moduleOf (program : Program) (places : Places) (entries : List Entry) : Module where
  toPlaces := places
  functions key := if (program.function key).isSome ∧ places.keeping key = false then"""),
("""/-- One function's forms and its code read together to their ends. -/
def Entry.right (program : Program) (places : Places) (entries : List Entry) : Entry → Bool
  | (key, signature, f) => match program.function key with
    | none => helps places entries key signature f
""","""/-- The locals an inner function puts what it keeps in. -/
def places_kept : List instr → List localidx
  | .LOCAL_GET 0 :: .STRUCT_GET none _ _ :: .LOCAL_SET place :: rest => place :: places_kept rest
  | _ => []

/-- A function used as a value: what stands in the table for it hands its parameters on, and an inner function takes what it keeps out of its struct, then
    does what its forms say. -/
def Closure.right (program : Program) (places : Places) (entries : List Entry) (key : String) (made : Closure) : Bool := match places.kinds.lookup made.kind, places.table[made.slot]? with
  | some kind, some x => match entries.find? fun (name, signature, _) => name = handing ∧ signature.place = x with
    | some (_, signature, f) => decide (f.typeidx_ = kind.place ∧ signature.takes.length = kind.takes.length + 1 ∧ signature.gives = kind.gives ∧ (∀ type ∈ kind.takes, type ≠ .nothing) ∧ kind.takes.length + 1 < 2 ^ 32 ∧ f.locals = []) &&
      match made.kept, entries.lookup key, program.function key with
      | none, some (own, _), some _ => decide (own.takes = kind.takes ∧ own.gives = kind.gives) && all_alike (passed 1 kind.takes.length ++ [.CALL own.place]) f.body
      | some inner, some (own, g), some body =>
        let kept := (places_kept g.body).take made.captured.length
        all_alike (.LOCAL_GET 0 :: .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX inner)), rfl⟩ :: (passed 1 kind.takes.length ++ [.CALL own.place])) f.body &&
        decide (own.takes.length = kind.takes.length + 1 ∧ own.gives = kind.gives ∧ body.parameters.length = kind.takes.length ∧ kept.length = made.captured.length ∧ kept.length < 2 ^ 32 ∧ kept.Nodup ∧
          ∀ place ∈ kept, kind.takes.length < place.toNat ∧ place.toNat < own.takes.length + g.locals.length) &&
        match after_code (retrieved inner 0 kept) g.body with
        | some code => match reads (moduleOf program places entries) (own.takes.length + g.locals.length) kind.gives 1000 true [] (kept_slots made.captured kept ++ entered 1 body.parameters kind.takes) [body.body] code with
          | some ([type], _, []) => decide (kind.gives.or_never type.plain)
          | _ => false
        | none => false
      | _, _, _ => false
    | none => false
  | _, _ => false

/-- One function's forms and its code read together to their ends. -/
def Entry.right (program : Program) (places : Places) (entries : List Entry) : Entry → Bool
  | (key, signature, f) => if key = handing ∨ places.keeping key = true then true else match program.function key with
    | none => helps places entries key signature f
"""),
("""[itemRead, itemAdded, itemSet, listOwned].all (fun key => (program.function key).isNone) &&""","""[itemRead, itemAdded, itemSet, listOwned].all (fun key => (program.function key).isNone && !places.keeping key) &&"""),
("""apart (·.tag) places.cases && entries.all (Entry.right program places entries)
""","""apart (·.tag) places.cases && entries.all (Entry.right program places entries) &&
    places.closures.all fun (key, made) => made.right program places entries key
"""),
("""    callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length
""","""    callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length ∧
    m.TYPES[f.typeidx_.toNat]? = some callee.TYPE
"""),
("""program.function key = none := fun key member => by
  simp only [compiles, Bool.and_eq_true] at check
  simpa using List.all_eq_true.mp check.1.1 key member""","""program.function key = none ∧ places.keeping key = false := fun key member => by
  simp only [compiles, Bool.and_eq_true] at check
  simpa using List.all_eq_true.mp check.1.1.1 key member"""),
)
