exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("memory",[("""by bv_decide
    rw [one]
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat', UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    omega""","""by
      apply UInt32.toNat_inj.mp
      have places (x y k : Nat) (few : x < 2 ^ k) : x ||| y <<< k = x + y <<< k := by rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt few, Nat.add_comm]
      have at1 : b.toNat <<< 8 % 2 ^ 32 = b.toNat <<< 8 := by rw [Nat.shiftLeft_eq]; omega
      have at2 : c.toNat <<< 16 % 2 ^ 32 = c.toNat <<< 16 := by rw [Nat.shiftLeft_eq]; omega
      have at3 : d.toNat <<< 24 % 2 ^ 32 = d.toNat <<< 24 := by rw [Nat.shiftLeft_eq]; omega
      simp only [UInt32.toNat_or, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod, at1, at2, at3]
      rw [places _ _ 8 (by omega), places _ _ 16 (by rw [Nat.shiftLeft_eq]; omega), places _ _ 24 (by simp only [Nat.shiftLeft_eq]; omega)]
      simp only [Nat.shiftLeft_eq]; omega
    rw [one]
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat', UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    omega""")])
edit("sound",[("(by simp [looks, narrows, kind64, narrow_word]) h⟩","""(by
      have low : numval.ofBits (.inn .I32) (word % 4294967296) = .I32 word.toUInt32 := by
        simp only [numval.ofBits, numval.I32.injEq]
        apply UInt32.toNat_inj.mp
        simp
      simp [looks, narrows, kind64, low]) h⟩""")])
edit("checks",[("open Language.Forms (Form Pattern Program limitOf)\n","open Language.Forms (Form Pattern Program limitOf)\nvariable [Hosted]\nset_option linter.unusedSectionVars false\n")])
