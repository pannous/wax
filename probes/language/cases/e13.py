from edit import edits
edits("wasm/checks.lean",
("import helpers\n","import helpers\nimport closures\n"),
("""    | [.prim operation forms], code => match own false labels slots forms code, rowOf operation with
      | some (types""","""    | [.function key names], code => match m.closures.lookup key, m.closing, m.base with
      | some made, some place, some start => match after_code (table_place start made) code, made.kept with
        | some (.REF_NULL _ :: .STRUCT_NEW struct :: rest), none => if names = [] ∧ struct = place then some ([.function made.kind], slots, rest) else none
        | some code, some inner => match gathered slots made.captured with
          | some taken => match after_code (taken ++ [.STRUCT_NEW inner, .STRUCT_NEW place]) code with
            | some rest => if names = made.captured.map (·.1) then some ([.function made.kind], slots, rest) else none
            | none => none
          | none => none
        | _, _ => none
      | _, _, _ => none
    | [.apply function arguments], code => match self false labels slots [function] code with
      | some ([.function word], between, .LOCAL_SET place :: .LOCAL_GET again :: .STRUCT_GET none struct 1 :: code) => match m.kinds.lookup word, m.closing with
        | some kind, some closing =>
          if again = place ∧ struct = closing ∧ between.unused place ∧ place.toNat < size ∧ between.lookup (.asked between.length) = none then
            match self false [] ((.asked between.length, place, .function word) :: between) arguments code with
            | some (types, _, .LOCAL_GET last :: .STRUCT_GET none struct' 0 :: .CALL_INDIRECT table type :: rest) =>
              if types = kind.takes ∧ last = place ∧ struct' = closing ∧ table = 0 ∧ type = .ofIdx kind.place then some ([kind.gives], between, rest) else none
            | _ => none
          else none
        | _, _ => none
      | _ => none
    | [.prim operation forms], code => match own false labels slots forms code, rowOf operation with
      | some (types"""),
)
