exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("sound",[("""(by
      have low : numval.ofBits (.inn .I32) (word % 4294967296) = .I32 word.toUInt32 := by
        simp only [numval.ofBits, numval.I32.injEq]
        apply UInt32.toNat_inj.mp
        simp
      simp [looks, narrows, kind64, low]) h⟩""","(by simp [looks, narrows, kind64, narrow_cut]) h⟩")])
