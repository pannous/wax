exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('instructions.lean',[("  | _ => fun _ _ _ _ => True\n\n","""  | .CVTOP to source operation => fun z held after given => ∃ a, held = [.CONST a] ∧ a.ntype = source ∧ after = z ∧
      ((∃ r ∈ cvtop_dispatch source to operation a.toBits, given = [.CONST (numval.ofBits to r)]) ∨ (cvtop_dispatch source to operation a.toBits = [] ∧ given = [.TRAP]))
  | .ARRAY_LEN => fun z held after given => after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address] ∧ (arrayinst_z z)[address]? = some kept ∧ given = [.CONST (.I32 (UInt32.ofNat kept.FIELDS.size))])
  | .ARRAY_GET sign _ => fun z held after given => ∃ i, after = z ∧ ((held = [.REF_NULL_ADDR, .CONST (.I32 i)] ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address, .CONST (.I32 i)] ∧ (arrayinst_z z)[address]? = some kept ∧ ((kept.FIELDS.size ≤ i.toNat ∧ given = [.TRAP]) ∨
        ∃ type field value, kept.FIELDS[i.toNat]? = some field ∧ unpackfield_ type sign field = some value ∧ given = [val_to_instr value]))
  | .ARRAY_SET x => fun z held after given => ∃ i value, (held = [.REF_NULL_ADDR, .CONST (.I32 i), val_to_instr value] ∧ after = z ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address, .CONST (.I32 i), val_to_instr value] ∧ (arrayinst_z z)[address]? = some kept ∧ ((kept.FIELDS.size ≤ i.toNat ∧ after = z ∧ given = [.TRAP]) ∨
        ∃ type item packed, type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧ i.toNat < kept.FIELDS.size ∧ packfield_ item.zt value = some packed ∧ with_array z address i.toNat packed = some after ∧ given = [])
  | .ARRAY_NEW_FIXED x n => fun z held after given => ∃ values type item packed, type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧ values.length = n.toNat ∧
      values.mapM (fun value => packfield_ item.zt value) = some packed ∧ held = vals_to_instrs values ∧ after = add_arrayinst z #[⟨type, packed.toArray⟩] ∧ given = [.REF_ARRAY_ADDR (arrayinst_z z).size]
  | .ARRAY_NEW_DEFAULT x => fun z held after given => ∃ n type item value, held = [.CONST (.I32 n)] ∧ after = z ∧ type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧
      default_val (unpack_ item.zt) = some value ∧ given = List.replicate n.toNat (val_to_instr value) ++ [.ARRAY_NEW_FIXED x n]
  /- a copy traps where one of the two is missing or too short; else it moves one item and copies the others, from the side that overwrites nothing still to be read -/
  | .ARRAY_COPY x y => fun z held after given => ∃ one other i j n, held = [one, .CONST (.I32 i), other, .CONST (.I32 j), .CONST (.I32 n)] ∧ after = z ∧
      ((given = [.TRAP] ∧ (one = .REF_NULL_ADDR ∨ other = .REF_NULL_ADDR ∨ (∃ address kept, one = .REF_ARRAY_ADDR address ∧ (arrayinst_z z)[address]? = some kept ∧ kept.FIELDS.size < i.toNat + n.toNat) ∨
          ∃ address kept, other = .REF_ARRAY_ADDR address ∧ (arrayinst_z z)[address]? = some kept ∧ kept.FIELDS.size < j.toNat + n.toNat)) ∨
        ∃ a b, one = .REF_ARRAY_ADDR a ∧ other = .REF_ARRAY_ADDR b ∧ ((n = 0 ∧ given = []) ∨ (n ≠ 0 ∧ ∃ type item, type_z z y = some type ∧ expanddt type = some (.ARRAY item) ∧
          ((i.toNat ≤ j.toNat ∧ given = [.REF_ARRAY_ADDR a, .CONST (.I32 i), .REF_ARRAY_ADDR b, .CONST (.I32 j), .ARRAY_GET (sx_of_zt item.zt) y, .ARRAY_SET x,
              .REF_ARRAY_ADDR a, .CONST (.I32 (i + 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + 1)), .CONST (.I32 (n - 1)), .ARRAY_COPY x y]) ∨
            (j.toNat < i.toNat ∧ given = [.REF_ARRAY_ADDR a, .CONST (.I32 (i + n - 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + n - 1)), .ARRAY_GET (sx_of_zt item.zt) y, .ARRAY_SET x,
              .REF_ARRAY_ADDR a, .CONST (.I32 i), .REF_ARRAY_ADDR b, .CONST (.I32 j), .CONST (.I32 (n - 1)), .ARRAY_COPY x y])))))
  | _ => fun _ _ _ _ => True

"""),
("    case br_if_false => exact","""    case cvtop_val => exact ⟨_, rfl, by assumption, rfl, .inl ⟨_, by assumption, rfl⟩⟩
    case cvtop_trap => exact ⟨_, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case br_if_false => exact"""),
("    case struct_get_struct => exact","""    case array_get_null => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    case array_get_oob => exact ⟨_, rfl, .inr ⟨_, _, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩⟩
    case array_get_array => exact ⟨_, rfl, .inr ⟨_, _, rfl, by assumption, .inr ⟨_, _, _, by assumption, by assumption, rfl⟩⟩⟩
    case array_len_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case array_len_array => exact ⟨rfl, .inr ⟨_, _, rfl, by assumption, rfl⟩⟩
    case array_new_default => exact ⟨_, _, _, _, rfl, rfl, by assumption, by assumption, by assumption, rfl⟩
    case array_copy_null1 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inl rfl⟩⟩
    case array_copy_null2 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inl rfl)⟩⟩
    case array_copy_oob1 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inr (.inl ⟨_, _, rfl, by assumption, by assumption⟩))⟩⟩
    case array_copy_oob2 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inr (.inr ⟨_, _, rfl, by assumption, by assumption⟩))⟩⟩
    case array_copy_zero => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inl ⟨by assumption, rfl⟩⟩⟩
    case array_copy_le => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inr ⟨by assumption, _, _, by assumption, by assumption, .inl ⟨by assumption, rfl⟩⟩⟩⟩
    case array_copy_gt => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inr ⟨by assumption, _, _, by assumption, by assumption, .inr ⟨by assumption, rfl⟩⟩⟩⟩
    case struct_get_struct => exact"""),
("  | _ => intro taken known same; root same\nend","""  | array_new_fixed => intro taken known same; root same; exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption, rfl, rfl, by simp_all⟩
  | array_set_null => intro taken known same; root same; exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩⟩
  | array_set_oob => intro taken known same; root same; exact ⟨_, _, .inr ⟨_, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩⟩
  | array_set_array => intro taken known same; root same; exact ⟨_, _, .inr ⟨_, _, rfl, by assumption, .inr ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩⟩⟩
  | _ => intro taken known same; root same
end""")])
