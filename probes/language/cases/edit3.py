from pathlib import Path
p=Path("starting.lean"); t=p.read_text()
t=t.replace("""theorem evaluated {z z' : state} (h : Eval_expr z e z' vs) : ∃ d, Within d z [] e z' (.values (vals_to_instrs vs)) := by
  obtain ⟨steps⟩ := h
  obtain ⟨n, run⟩ := takes_of_steps steps
""","""/-- One instruction that asks the machine for no memory. -/
def Modest (code : expr) : Prop := ∃ e, code = [e] ∧ (instr_is_val e ≠ none ∨ (∃ type, e = .REF_NULL type) ∨ ∃ x, e = .REF_FUNC x)
theorem not_refused {start next : config} (refused : Amid Refusal start next) : ¬ Modest start.2 := by
  induction refused with
  | here refused => rintro ⟨e, same, _⟩; cases refused; simp at same
  | @among _ inner _ _ under rest inside _ ih =>
    rintro ⟨e, same, which⟩
    have some_inside : inner ≠ [] := by
      rintro rfl
      exact ih' inside
    simp only [List.append_eq_singleton_iff] at same
    exact ih ⟨e, by simp_all, which⟩
  | _ => rintro ⟨e, same, which⟩; cases same; simp [instr_is_val] at which
theorem modest_steps {start stop : config} (steps : Steps start stop) : Modest start.2 → ∃ n, Takes n start stop := by
  induction steps with
  | refl => exact fun _ => ⟨0, .none⟩
  | trans step _ ih =>
    intro modest
    have kept := fun refused => not_refused refused modest
    obtain ⟨e, same, which⟩ := modest
    have after : Modest _ := by
      rcases which with value | ⟨type, rfl⟩ | ⟨x, rfl⟩
      · exact absurd (same ▸ values_cons value values_nil) (values_rest step)
      · obtain ⟨under, held, given, shape, gives, rfl, _, rfl⟩ := own_follows step kept values_nil same
        obtain rfl : under = [] := by simpa using shape.symm
        exact ⟨_, gives, .inl (by simp [instr_is_val])⟩
      · obtain ⟨under, held, given, shape, gives, _, _, rfl, _, rfl⟩ := own_follows step kept values_nil same
        obtain rfl : under = [] := by simpa using shape.symm
        exact ⟨_, gives, .inl (by simp [instr_is_val])⟩
    obtain ⟨n, run⟩ := ih after
    exact ⟨_, .step (.own step kept) run⟩
theorem initial_modest (is : initial e = some v) : Modest e := by
  unfold initial at is
  split at is
  · exact ⟨_, rfl, .inl (by simp [instr_is_val])⟩
  · exact ⟨_, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  · cases is
theorem referred_modest (is : referred m e = some r) : Modest e := by
  unfold referred at is
  split at is
  · exact ⟨_, rfl, .inr (.inr ⟨_, rfl⟩)⟩
  · exact ⟨_, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  · cases is

theorem evaluated {z z' : state} (modest : Modest e) (h : Eval_expr z e z' vs) : ∃ d, Within d z [] e z' (.values (vals_to_instrs vs)) := by
  obtain ⟨steps⟩ := h
  obtain ⟨n, run⟩ := modest_steps steps modest
""")
a,b=t.split("theorem referred_is",1)
a=a.replace(":= evaluated h",":= evaluated (initial_modest is) h"); b=b.replace(":= evaluated h",":= evaluated (referred_modest is) h",1)
t=a+"theorem referred_is"+b
# inner nonempty
t=t.replace("""    have some_inside : inner ≠ [] := by
      rintro rfl
      exact ih' inside
    simp only [List.append_eq_singleton_iff] at same
    exact ih ⟨e, by simp_all, which⟩""","""    have some_inside : inner ≠ [] := by
      intro none
      have more : ∀ {start next : config}, Amid Refusal start next → start.2 ≠ [] := by
        intro _ _ refused
        induction refused with
        | here refused => cases refused; simp
        | among _ _ ih => simpa using fun _ no => absurd no ih
        | _ => simp
      exact more inside none
    simp only [List.append_eq_singleton_iff] at same
    exact ih ⟨e, by simp_all, which⟩""")
p.write_text(t)
