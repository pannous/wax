from edit import edits
edits("wasm/patterns.lean",
("  cases stands with | case known' _ _ count =>\n  cases known.symm.trans known'\n  simp only [Pattern.held, ite_true]","  cases stands with | boxed _ _ _ plain inner => rcases plain with rfl | rfl <;> cases inner\n  | case known' _ _ count =>\n  cases known.symm.trans known'\n  simp only [Pattern.held, ite_true]"),
("""/-- This code puts this value on the stack, in this store and every later one""","""/-- The null test of no reference says yes. -/
theorem absent_ends {z : state} {stack : List val} (h : Within d z (pushed (.ref .REF_NULL_ADDR :: stack)) (.REF_IS_NULL :: rest) after outcome) :
    Within d z (pushed (number (.I32 1) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨_, rfl⟩ | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (number (.I32 1))) values_nil) h
  · exact absurd rfl no
/-- What must be there traps where it is missing. -/
theorem missing_traps {z : state} {stack : List val} (h : Within d z (pushed (.ref .REF_NULL_ADDR :: stack)) (.REF_AS_NON_NULL :: rest) after outcome) : after = z ∧ outcome = .trap := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨_, rfl⟩ | ⟨no, _⟩
  · exact ends_trap h
  · exact absurd rfl no
theorem there_ends {z : state} {stack : List val} (h : Within d z (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_AS_NON_NULL :: rest) after outcome) :
    Within d z (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨no, _⟩ | ⟨_, rfl⟩
  · cases no
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (.ref (.REF_STRUCT_ADDR address))) values_nil) h

/-- This code puts this value on the stack, in this store and every later one"""),
)
edits("wasm/standing.lean",
("""theorem Slots.inside.grows {known""","""/-- A value of a type that asks for one is not missing. -/
theorem Stands.there (h : Stands heap s type value [v]) (always : ∀ item, type ≠ .optional item) : value ≠ .nothing := by
  rintro rfl
  cases h with
  | absent | boxed => exact always _ rfl

theorem Slots.inside.grows {known"""),
)
edits("wasm/sound.lean",
("""  | same _ known ih =>
""","""  | absent _ =>
    intro pins d state s locals stack rest final outcome _ ready good h
    have h := null_ends h
    exact .inl ⟨state, s, locals, _, [_], .cons .nothing .nil, Stands.absent.all, .refl ready, good, by rw [List.singleton_append, pushed_cons]; exact h⟩
  | boxed _ known plain ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [carries.serves.boxes] at known
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single (by rcases plain with rfl | rfl <;> nofun)
    obtain ⟨s2, address, type, typed, quiet, there, h⟩ := closed_ends (vs := [v]) (stack := stack) (carries.serves.boxed _ _ known) (Heap.box_frozen known) later1.1 rfl h
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, (Stands.boxed known typed (by simpa using there) plain (value.later quiet.later)).all, later1.trans quiet.later, good1.quiet quiet, h⟩
  | missing _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    cases value with
    | absent => exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, absent_ends h⟩
    | boxed _ _ _ plain inner =>
      have h := present_ends h
      rcases plain with rfl | rfl <;> cases inner <;>
        exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, h⟩
  | opened _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    cases value with
    | absent =>
      obtain ⟨rfl, rfl⟩ := missing_traps h
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim give1 (same.trans rfl) (by simp)).stops (by simp), later1, rfl, .falls .stopped good1.objects⟩)
    | boxed _ _ there plain inner =>
      have h := get_ends there rfl (there_ends h)
      exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (optional_there (inner.there (by rcases plain with rfl | rfl <;> nofun)))) (by simp)) .nil, inner.all, later1, good1, h⟩
  | there _ some_value always ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (optional_there (value.there always))) (by simp)) .nil, value.all, later1, good1, h⟩
  | same _ known ih =>
"""),
)
s=open("wasm/sound.lean").read()
i=s.index("theorem compiled_meets")
j=s.rfind("\n\n",0,i)
s=s[:j]+"""

theorem optional_there {state : State} (there : value ≠ .nothing) : state.operate "optional_value" [value] = (state, .value value) := by
  cases value <;> first | rfl | exact absurd rfl there"""+s[j:]
open("wasm/sound.lean","w").write(s)
