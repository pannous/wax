exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("held",[
("""    show w.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]; rfl
""","""    simp only [int32_signed]; split <;> split <;> omega
"""),
("exact .inl (past (by rfl) (.inr rfl))\n  by_cases","exact .inl (past (by rfl) (.inl rfl))\n  by_cases"),
("    simp only [UInt32.toNat_ofNat', wanted, page, heldBefore]; omega","    simp only [UInt32.toNat_ofNat', wanted, page, heldBefore]\n    rw [show 65536 % 2 ^ 32 = 65536 from rfl, show (65536 + 16) % 2 ^ 32 = 65552 from rfl]; omega"),
("by simpa [locals, held_code] using body\n  have body := looks","by\n    have empty : default_val (.numtype (.inn .I32)) = some (number (.I32 0)) := rfl\n    simpa [locals, held_code, empty] using body\n  have body := looks"),
])
