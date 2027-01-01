/- Functions that only fail, whatever their arguments do, and calls of which only the values count that they give. -/
import whenever
namespace Language.Forms

mutual
/-- The form comes to a value or fails; it does not leave the function or the loop it stands in. -/
def Form.inner : Form → Bool
  | .text _ | .number _ | .truth _ | .nothing | .name _ | .shared _ | .function _ _ => true
  | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms | .block forms => allInner forms
  | .get form _ | .set _ form => form.inner
  | .choose one two three => one.inner && two.inner && three.inner
  | .put one _ two => one.inner && two.inner
  | .apply form forms => form.inner && allInner forms
  | _ => false
def allInner : List Form → Bool
  | [] => true
  | form :: forms => form.inner && allInner forms
end
/-- A value, or no ending of the form's own. -/
def Outcome.plain : Outcome → Prop
  | .given _ | .left | .next => False
  | _ => True
theorem called_plain (outcome : Outcome) : (called outcome).plain := by cases outcome <;> trivial
theorem runAll_plain {one : State → Form → State × Outcome} (h : ∀ state form, form.inner = true → (one state form).2.plain) (forms : List Form) :
    ∀ state, allInner forms = true → ∀ ending, (runAll one state forms).2 = .inr ending → ending.plain := by
  induction forms with
  | nil => intro state _ ending is; cases is
  | cons form forms ih =>
    intro state inner ending is
    simp only [allInner, Bool.and_eq_true] at inner
    have first := h state form inner.1
    unfold runAll at is
    split at is
    · next now value _ =>
      split at is
      · next rest => cases is
      · next rest => cases is; exact ih now inner.2 _ (by rw [rest])
    · next ends => cases is; rwa [ends] at first
theorem item_plain (item : Option Value) : ((item.map .value).getD noItem).plain := by cases item <;> trivial
theorem worded_plain (name : String) (values : List Value) : (worded name values).plain := by
  unfold worded; split
  · split <;> trivial
  · trivial
theorem operation_plain (name : String) (values : List Value) : (operation name values).plain := by
  unfold operation; split <;> first | trivial | (split <;> trivial) | (split <;> first | trivial | (split <;> trivial)) | (unfold of_word; split <;> first | trivial | exact worded_plain .. | (split <;> trivial))
theorem outside_plain (world : Host.World) (name : String) (values : List Value) : (outside world name values).2.plain := by
  have low_plain {n : Int} {go : UInt32 → Host.World × Outcome} (h : ∀ n, (go n).2.plain) : (low world n go).2.plain := by unfold low; split; exact h _; trivial
  have met_plain (after : Option Host.World) : (met world after).2.plain := by cases after <;> trivial
  unfold outside; split
  · exact low_plain fun _ => by split <;> trivial
  · exact low_plain fun _ => by split <;> trivial
  · exact low_plain fun _ => by split <;> first | trivial | exact met_plain _
  · exact low_plain fun _ => by split <;> first | trivial | exact met_plain _
  · split <;> trivial
  · exact low_plain fun _ => low_plain fun _ => low_plain fun _ => low_plain fun _ => by split <;> trivial
  · exact low_plain fun _ => trivial
  · exact operation_plain ..
theorem operate_plain (program : Program) (state : State) (name : String) (values : List Value) : (program.operate state name values).2.plain := by
  unfold Program.operate; split
  · trivial
  · unfold State.operate; split <;> first
      | exact outside_plain ..
      | (split <;> first
          | trivial
          | (split <;> first | trivial | exact item_plain _))
/-- A form that leaves nothing it stands in comes to a value or fails. -/
theorem run_plain (program : Program) (depth : Nat) : ∀ state form, form.inner = true → (run program depth state form).2.plain := by
  induction depth with
  | zero => intro _ _ _; trivial
  | succ depth ih =>
    have all := fun state forms => runAll_plain ih forms state
    intro state form inner
    rw [run.eq_def]
    cases form <;> first | exact absurd inner Bool.false_ne_true | skip
    all_goals simp only [Form.inner, Bool.and_eq_true] at inner
    all_goals dsimp only
    case get form _ =>
      have := ih state form inner
      split
      · split <;> trivial
      · exact this
    case set _ form =>
      have := ih state form inner
      split
      · trivial
      · exact this
    case prim =>
      split
      · exact operate_plain ..
      · next is => exact all _ _ inner _ (by rw [is])
    case put one _ two =>
      split
      · unfold State.changed; split
        · split <;> trivial
        · trivial
      · next is => exact all state [one, two] (by simp [allInner, inner]) _ (by rw [is])
    case choose one two three =>
      have := ih state one inner.1.1
      split
      · exact ih _ _ inner.1.2
      · exact ih _ _ inner.2
      · trivial
      · exact this
    case apply form forms =>
      split
      · next is => exact all state (form :: forms) (by simp [allInner, inner]) _ (by rw [is])
      · split
        · trivial
        · split
          · exact called_plain _
          · trivial
      · trivial
    case call =>
      split
      · next is => exact all _ _ inner _ (by rw [is])
      · split
        · trivial
        · split
          · exact called_plain _
          · trivial
    all_goals first
      | trivial
      | (split <;> first | trivial | (next is => exact all _ _ inner _ (by rw [is])))
/-- A function whose body fails with every argument never gives a value. -/
theorem Never.of_body {program : Program} {key : String} {function : Function} {arguments : List Form} (known : program.function key = some function) (inner : allInner arguments = true)
    (body : ∀ state after outcome, Ends program state function.body after outcome → outcome.fails) : Never program key arguments := by
  rintro state after outcome ⟨over, depth, ran⟩
  cases depth with
  | zero => simp only [run] at ran; cases ran; exact absurd rfl over
  | succ depth =>
    simp only [run, known] at ran
    split at ran
    · next is =>
      have := runAll_plain (run_plain program depth) arguments state inner _ (by rw [is])
      cases ran
      cases outcome <;> first | trivial | exact this.elim | exact absurd rfl over | exact (runAll_no_value is).elim
    · split at ran
      · cases ran
        generalize is : run program depth _ function.body = result at over ⊢
        rcases result with ⟨last, ending⟩
        have ended : ending ≠ .deeper := called_deeper over
        have := body _ _ _ ⟨ended, depth, is⟩
        cases ending <;> first | trivial | exact this.elim
      · cases ran; trivial
/-- Forms of which the last never gives a value never give one together. -/
theorem runAll_failing {program : Program} {depth : Nat} {form : Form} (fails : ∀ state after outcome, Ends program state form after outcome → outcome.fails) : ∀ (forms : List Form) (state after : State) (values : List Value),
    runAll (run program depth) state (forms ++ [form]) = (after, .inl values) → False := by
  intro forms
  induction forms with
  | nil =>
    intro state after values ran
    simp only [List.nil_append, runAll] at ran
    split at ran
    · next is => exact (fails _ _ _ ⟨by simp, depth, is⟩).elim
    · cases ran
  | cons first forms ih =>
    intro state after values ran
    simp only [List.cons_append, runAll] at ran
    split at ran
    · split at ran
      · next rest => exact ih _ _ _ rest
      · cases ran
    · cases ran
/-- A block of which the last form never gives a value fails, or is not followed to its end. -/
theorem Meets.failing {program : Program} {forms : List Form} {form : Form} {state : State} {post : Post} (some_ : program.reach.isSome) (inner : allInner (forms ++ [form]) = true)
    (fails : ∀ state after outcome, Ends program state form after outcome → outcome.fails) (easy : post.easy) : Meets program (.block (forms ++ [form])) state post := by
  obtain ⟨reach, is⟩ := Option.isSome_iff_exists.mp some_
  by_cases over : (run program reach.depth state (.block (forms ++ [form]))).2 = .deeper
  · exact .inl ⟨reach, is, over⟩
  · refine .inr ⟨_, _, ⟨over, reach.depth, rfl⟩, easy _ _ ?_⟩
    have plain := run_plain program reach.depth state (.block (forms ++ [form])) inner
    generalize reach.depth = depth at over plain ⊢
    cases depth with
    | zero => exact absurd rfl over
    | succ depth =>
      rw [run.eq_def] at over plain ⊢
      dsimp only at over plain ⊢
      cases ran : runAll (run program depth) state (forms ++ [form]) with
      | mk last result =>
        rw [ran] at over plain
        cases result with
        | inl values => exact (runAll_failing fails _ _ _ _ ran).elim
        | inr ending => cases ending <;> first | trivial | exact plain.elim | exact absurd rfl over | exact (runAll_no_value (by rw [ran])).elim
/-- A handler that fails whatever it is given leaves the form it guards as easy as it was. -/
theorem Post.tried_easy {program : Program} {key : String} {handler : Form} {post : Post} (easy : post.easy) (fails : ∀ state, Meets program handler state post) :
    Post.easy (fun outcome state => match outcome.caught with | some value => Meets program handler (state.write key value) post | none => post outcome state) := by
  intro outcome state failed
  show match outcome.caught with | some value => _ | none => _
  split
  · exact fails _
  · exact easy _ _ failed
end Language.Forms
