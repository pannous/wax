/- What every term the checker computes keeps: it is closed, each of its free variables has a type, each constant in it has as many levels as its declaration, and each number is a count, and fields are counted from one. -/
import lasting
namespace Language.Kernel
set_option maxHeartbeats 1000000

/-- The types of the free variables made so far, the first one's first; they are numbered from 1. -/
def typedBy (types : List Term) : Hypotheses := fun id => if 0 < id then types[(id - 1).toNat]? else none
theorem typedBy_later (types more : List Term) : Later (typedBy types) (typedBy (types ++ more)) := by
  intro id type is
  unfold typedBy at is ⊢
  split at is
  · next high => rw [ite_eq_left high, List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]; exact is
  · cases is
theorem typedBy_cut {types : List Term} {id : Int} {type : Term} (is : typedBy types id = some type) : 0 < id ∧ id ≤ types.length := by
  unfold typedBy at is
  split at is
  · next high => have := (List.getElem?_eq_some_iff.mp is).1; exact ⟨high, by omega⟩
  · cases is

/-- The term is whole under this many binders. -/
def Fit (world : World) (types : List Term) : Nat → Term → Prop
  | depth, .bound index => index < depth
  | _, .free id => ∃ type, typedBy types id = some type
  | _, .constant id levels => ∀ declared, world.declared id = some declared → levels.length = declared.levels.length
  | depth, .apply one other => Fit world types depth one ∧ Fit world types depth other
  | depth, .lambda domain body | depth, .pi domain body => Fit world types depth domain ∧ Fit world types (depth + 1) body
  | depth, .letIn type value body => Fit world types depth type ∧ Fit world types depth value ∧ Fit world types (depth + 1) body
  | depth, .projection _ field of => 0 < field ∧ Fit world types depth of
  | _, .numeral value => 0 ≤ value
  | _, .large limbs => ∃ parts : List Nat, limbs = parts.map Int.ofNat ∧ Bounded parts ∧ Topped parts ∧ 0 < worth parts
  | _, _ => True

variable {world : World} {types : List Term}
theorem Fit.later (more : List Term) {term : Term} : ∀ {depth}, Fit world types depth term → Fit world (types ++ more) depth term := by
  induction term with
  | free => rintro _ ⟨type, is⟩; exact ⟨type, typedBy_later _ _ is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Fit.deeper {term : Term} : ∀ {depth more}, Fit world types depth term → depth ≤ more → Fit world types more term := by
  induction term with
  | bound => exact fun h le => Nat.lt_of_lt_of_le h le
  | apply _ _ ih jh => exact fun ⟨a, b⟩ le => ⟨ih a le, jh b le⟩
  | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ le => ⟨ih a le, jh b (Nat.succ_le_succ le)⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ le => ⟨ih a le, jh b le, kh c (Nat.succ_le_succ le)⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ le => ⟨one, ih a le⟩
  | _ => exact fun h _ => h
theorem Fit.whole {term : Term} : ∀ {depth}, Fit world types depth term → term.loose ≤ depth := by
  induction term with
  | bound => exact fun h => h
  | apply _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; have := ih a; have := jh b; have := kh c; simp only [Term.loose]; omega
  | projection _ _ _ ih => exact fun h => ih h.2
  | _ => intros; exact Nat.zero_le _
theorem Fit.closed {term : Term} (h : Fit world types 0 term) : term.loose = 0 := Nat.le_zero.mp h.whole
/-- The checker has a type for each free variable of the term. -/
def Term.Known (types : List Term) (term : Term) : Prop := ∀ id ∈ term.frees, ∃ type, typedBy types id = some type
theorem Fit.known {term : Term} : ∀ {depth}, Fit world types depth term → term.Known types := by
  induction term with
  | free => intro _ h id at_; simp only [Term.frees, List.mem_singleton] at at_; subst at_; exact h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ ⟨a, b⟩ id at_; simp only [Term.frees, List.mem_append] at at_; exact at_.elim (ih a id) (jh b id)
  | letIn _ _ _ ih jh kh => intro _ ⟨a, b, c⟩ id at_; simp only [Term.frees, List.mem_append] at at_; exact at_.elim (·.elim (ih a id) (jh b id)) (kh c id)
  | projection _ _ _ ih => exact fun h => ih h.2
  | _ => intro _ _ id at_; simp [Term.frees] at at_
/-- Where no variable is supposed a whole term names none. -/
theorem Fit.names_none {term : Term} {depth : Nat} (h : Fit world [] depth term) : term.frees = [] := List.eq_nil_iff_forall_not_mem.mpr fun id at_ => by
  obtain ⟨_, is⟩ := h.known id at_
  simp [typedBy] at is

/-- Values put for the outermost variables. -/
theorem Fit.placed {values : List Term} (all : ∀ value ∈ values, Fit world types 0 value) {term : Term} : ∀ {depth}, Fit world types (depth + values.length) term → Fit world types depth (term.placed values depth) := by
  induction term with
  | bound index =>
    intro depth h
    simp only [Fit] at h
    simp only [Term.placed]
    split
    · assumption
    · split
      · next low =>
        obtain ⟨value, is⟩ : ∃ value, values[values.length - 1 - (index - depth)]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [is]; exact (all _ (List.mem_of_getElem? is)).deeper (Nat.zero_le _)
      · omega
  | apply _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩; exact ⟨ih a, jh (by rwa [Nat.add_right_comm] at b)⟩
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; exact ⟨ih a, jh b, kh (by rwa [Nat.add_right_comm] at c)⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
/-- Levels put for parameters. -/
theorem Fit.given (names : List String) (levels : List Level) {term : Term} : ∀ {depth}, Fit world types depth term → Fit world types depth (term.given names levels) := by
  induction term with
  | constant => intro depth h declared is; rw [List.length_map]; exact h declared is
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
/-- A free variable made a binder's own. -/
theorem Fit.enclosed (id : Int) (constant : Bool) {term : Term} : ∀ {depth}, Fit world types depth term → Fit world types (depth + 1) (term.enclosed id constant depth) := by
  induction term with
  | bound => exact fun h => Nat.lt_succ_of_lt h
  | free => intro depth h; simp only [Term.enclosed]; split <;> first | exact Nat.lt_succ_self _ | exact h
  | constant => intro depth h; simp only [Term.enclosed]; split <;> first | exact Nat.lt_succ_self _ | exact h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Fit.applied {depth : Nat} {given : List Term} (all : ∀ value ∈ given, Fit world types depth value) : ∀ {function : Term}, Fit world types depth function → Fit world types depth (function.applied given) := by
  induction given with
  | nil => exact fun h => h
  | cons value given ih => exact fun h => ih (fun value at_ => all value (List.mem_cons_of_mem _ at_)) (function := .apply _ value) ⟨h, all value (List.mem_cons_self ..)⟩
theorem Fit.parts {depth : Nat} {given : List Term} : ∀ {function : Term}, Fit world types depth (function.applied given) → Fit world types depth function ∧ ∀ value ∈ given, Fit world types depth value := by
  induction given with
  | nil => exact fun h => ⟨h, by simp⟩
  | cons value given ih =>
    intro function h
    obtain ⟨⟨a, b⟩, all⟩ := ih (function := .apply function value) h
    exact ⟨a, fun value at_ => (List.mem_cons.mp at_).elim (· ▸ b) (all value)⟩
theorem Fit.within {count : Nat} : ∀ {term : Term} {depth}, Fit world types depth term → count ≤ term.binders → Fit world types (depth + count) (term.within count) := by
  induction count with
  | zero => intro term depth h _; rw [Term.within_none]; exact h
  | succ count ih =>
    intro term depth h low
    cases term with
    | lambda _ body => have := ih (term := body) h.2 (by simpa [Term.binders] using low); rwa [Nat.add_right_comm] at this
    | _ => simp [Term.binders] at low
theorem Fit.given_all {function : Term} {given : List Term} (h : Fit world types 0 function) (all : ∀ value ∈ given, Fit world types 0 value) : Fit world types 0 (function.given_all given) := by
  refine Fit.applied (fun value at_ => all value (List.mem_of_mem_drop at_)) (Fit.placed (fun value at_ => all value (List.mem_of_mem_take at_)) ?_)
  have := h.within (count := min function.binders given.length) (Nat.min_le_left _ _)
  rwa [show (List.take (min function.binders given.length) given).length = min function.binders given.length by simp]

/-! ### Computing is equal by definition -/
variable {hypotheses : Hypotheses}
theorem Becomes.applied {given : List Term} : ∀ {one other : Term}, Becomes world hypotheses one other → Becomes world hypotheses (one.applied given) (other.applied given) := by
  induction given with
  | nil => exact fun h => h
  | cons value given ih => exact fun h => ih (.apply h (.here _))
theorem Term.Steps.becomes {one other : Term} (step : one.Steps other) : Becomes world hypotheses one other := by
  induction step with
  | beta => exact .beta
  | head _ _ ih => exact .apply ih (.here _)
theorem Term.Steps.frees {one other : Term} (step : one.Steps other) : other.frees ⊆ one.frees := by
  induction step with
  | beta =>
    intro id at_
    simp only [Term.frees, List.mem_append]
    rcases frees_placed_all at_ with at_ | ⟨_, among, at_⟩
    · exact .inl (.inr at_)
    · exact .inr (List.mem_singleton.mp among ▸ at_)
  | head _ _ ih => exact fun id at_ => by simp only [Term.frees, List.mem_append] at at_ ⊢; exact at_.imp_left (ih ·)
theorem Term.Reaches.becomes {one other : Term} (steps : one.Reaches other) : Becomes world hypotheses one other := by
  induction steps with
  | here => exact .here _
  | step first last ih => exact .past (fun id at_ => .named (first.frees at_)) first.becomes ih
theorem Term.Reaches.frees {one other : Term} (steps : one.Reaches other) : other.frees ⊆ one.frees := by
  induction steps with
  | here => exact fun _ at_ => at_
  | step first _ ih => exact fun _ at_ => first.frees (ih at_)
end Language.Kernel
