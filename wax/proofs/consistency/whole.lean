/- What the rules speak of is closed: a term that has a type names no binder outside it, and neither does its type, nor what it computes to. -/
import rules_taken
namespace Language.Kernel
variable {world : World} {h : Hypotheses}

/-! ### Binders of the terms the rules make -/

theorem Term.applied_whole {args : List Term} : ∀ {f : Term}, (f.applied args).loose = 0 ↔ f.loose = 0 ∧ ∀ one ∈ args, one.loose = 0 := by
  induction args with
  | nil => intro f; simp [Term.applied]
  | cons one rest ih => intro f; rw [show f.applied (one :: rest) = (Term.apply f one).applied rest from rfl, ih]; simp [Term.loose, and_assoc]
theorem Term.under_loose {t : Term} : ∀ {count depth : Nat}, t.loose ≤ depth → (t.under count).loose ≤ depth + count := by
  induction t with
  | pi _ _ _ jh => intro count depth low; cases count with
    | zero => exact low
    | succ count => simp only [Term.loose] at low; have := jh (count := count) (depth := depth + 1) (by omega); simp only [Term.under]; omega
  | _ => intro count depth low; cases count <;> exact Nat.le_add_right_of_le low
theorem Term.placed_loose {values : List Term} (whole : ∀ v ∈ values, v.loose = 0) {t : Term} : ∀ {depth : Nat}, t.loose ≤ depth + values.length → (t.placed values depth).loose ≤ depth := by
  induction t with
  | bound index =>
    intro depth low; simp only [Term.loose] at low; simp only [Term.placed]
    split
    · simp only [Term.loose]; omega
    · have low : values.length - 1 - (index - depth) < values.length := by omega
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem low]; have := whole _ (List.getElem_mem low); simp only [Option.getD_some]; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.placed, Term.loose]
theorem Term.loose_placed {v t : Term} : ∀ {depth : Nat}, (t.placed [v] depth).loose ≤ depth → t.loose ≤ depth + 1 := by
  induction t with
  | bound index =>
    intro depth low; simp only [Term.placed, List.length_singleton] at low
    split at low
    · simp only [Term.loose] at low ⊢; omega
    · split at low
      · simp only [Term.loose]; omega
      · simp only [Term.loose] at low ⊢; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.loose]
theorem Term.enclosed_loose {key : Int} {t : Term} : ∀ {depth : Nat}, t.loose ≤ depth → (t.enclosed key false depth).loose ≤ depth + 1 := by
  induction t with
  | free id => intro depth _; simp only [Term.enclosed]; split <;> simp [Term.loose]
  | bound index => intro depth low; simp only [Term.enclosed, Term.loose] at low ⊢; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.enclosed, Term.loose]
theorem Term.given_loose {names : List String} {levels : List Level} {t : Term} : (t.given names levels).loose = t.loose := by induction t <;> simp_all [Term.given, Term.loose]
theorem Term.count_whole {t : Term} {count : Nat} (is : t.count = some count) : t.loose = 0 ∧ t.frees = [] := by cases t <;> simp_all [Term.count, Term.loose, Term.frees]
theorem Fit.loose {world : World} {types : List Term} {t : Term} : ∀ {depth : Nat}, Fit world types depth t → t.loose ≤ depth := by
  induction t with
  | bound index => intro depth is; exact is
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | apply _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; have := ih a; have := jh b; have := kh c; simp only [Term.loose]; omega
  | projection _ _ _ ih => intro depth ⟨_, a⟩; exact ih a
  | _ => intros; simp [Term.loose]

/-! ### What is typed, its type, and what it computes to -/

/-- What is typed is closed. -/
theorem Typed.whole {h : Hypotheses} {t type : Term} : Typed world h t type → t.loose = 0
  | .free _ | .sort | .constant _ _ | .text _ => rfl
  | .apply f _ _ a _ => by simp [Term.loose, f.whole, a.whole]
  | .lambda domain _ _ body | .pi domain _ _ body _ _ => by have := Term.loose_placed (Nat.le_of_eq body.whole); simp [Term.loose, domain.whole]; omega
  | .letIn type _ value _ body => by have := Term.loose_placed (Nat.le_of_eq body.whole); simp [Term.loose, type.whole, value.whole]; omega
  | .number is _ => (Term.count_whole is).1
  | .field of _ _ _ _ _ _ _ => of.whole
/-- What a world's rules speak of names no binder outside it. -/
structure World.Closed (world : World) : Prop where
  types : ∀ id declared, world.declared id = some declared → declared.type.loose = 0
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.loose = 0
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, rule.loose = 0
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], term.loose = 0
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.loose = 0 ∧ negative.loose = 0
  truths : ∀ yes no, world.truths = some (yes, no) → yes.loose = 0 ∧ no.loose = 0
  text : ∀ type, world.text = some type → type.loose = 0
  singles : ∀ id single, world.single id = some single → single.type.loose = 0
theorem World.Settled.closed (settled : world.Settled) : world.Closed where
  types _ _ known := Nat.le_zero.mp (settled.whole.types _ _ known).loose
  values _ _ _ known kind := Nat.le_zero.mp (settled.whole.values _ _ _ known kind).loose
  rules _ _ _ known kind _ among := Nat.le_zero.mp (settled.whole.rules _ _ _ known kind _ among).loose
  counting _ known _ among := Nat.le_zero.mp (settled.whole.counting _ known _ among).loose
  signs _ _ known := (settled.whole.signs _ _ known).imp (Nat.le_zero.mp ·.loose) (Nat.le_zero.mp ·.loose)
  truths _ _ known := (settled.whole.truths _ _ known).imp (Nat.le_zero.mp ·.loose) (Nat.le_zero.mp ·.loose)
  text _ known := Nat.le_zero.mp (settled.whole.literals _ known).loose
  singles _ _ known := Nat.le_zero.mp (settled.whole.structures _ _ known).1.loose
/-- What a function on counts gives is closed. -/
theorem Shortcut.Gives.closed (closed : world.Closed) {counting : Counting} (known : world.counting = some counting) {shortcut : Shortcut} {a b : Nat} {result : Term} (gives : shortcut.Gives counting world.signs a b result) : result.loose = 0 := by
  have of := closed.counting _ known
  cases gives with
  | same | within => exact of _ (by simp)
  | unlike | above => exact of _ (by simp)
  | whole signs _ is => simp [Term.loose, (closed.signs _ _ signs).1, (Term.count_whole is).1]
  | below signs _ is => simp [Term.loose, (closed.signs _ _ signs).2, (Term.count_whole is).1]
  | _ is => exact (Term.count_whole is).1
/-- What a closed term computes to is closed. -/
theorem Becomes.whole (closed : world.Closed) {one other : Term} : Becomes world h one other → one.loose = 0 → other.loose = 0
  | .here _, whole => whole
  | .past _ is rest, whole => rest.whole closed (is.whole closed whole)
  | .apply f a, whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole ⊢; exact ⟨f.whole closed whole.1, a.whole closed whole.2⟩
  | .projection is, whole => is.whole closed whole
  | .beta, whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole; exact Nat.le_zero.mp (Term.placed_loose (by simpa using whole.2) (by simp; omega))
  | .zeta, whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole; exact Nat.le_zero.mp (Term.placed_loose (by simpa using whole.1.2) (by simp; omega))
  | .delta known _, _ => by rw [Term.given_loose]; exact closed.values _ _ _ known rfl
  | .iota known _ _ _ rule, whole => by
    simp only [Term.applied_whole, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at whole
    rw [Term.applied_whole, Term.given_loose]
    exact ⟨closed.rules _ _ _ known rfl _ (List.mem_of_getElem? rule), fun one among => (List.mem_append.mp among).elim (fun among => whole.2.1 _ (List.mem_of_mem_take among)) (whole.2.2.2.2 _)⟩
  | .field _ _ _ at_, whole => by simp only [Term.loose, Term.applied_whole, List.mem_append, or_imp, forall_and] at whole; exact whole.2.2 _ (List.mem_of_getElem? at_)
  | .lifted _ _ _ at_, whole | .induced _ _ _ at_, whole => by
    have among := List.mem_of_getElem? at_
    simp only [Term.applied_whole, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at whole
    simp [Term.loose, whole.2.1 _ among, whole.2.2.2]
  | .joined _, _ => rfl
  | .compared _ truths, _ => by have := closed.truths _ _ truths; split <;> simp [this]
  | .none known _, _ => closed.counting _ known _ (by simp)
  | .next known _ smaller, _ => by simp [Term.loose, closed.counting _ known, (Term.count_whole smaller).1]
  | .shortcut _ known _ _ gives, _ => gives.closed closed known
  | .expanded _ _ _ _ typed _ _, whole => by
    have := Term.applied_whole.mp typed.whole
    exact Term.applied_whole.mpr ⟨rfl, fun one among => (List.mem_append.mp among).elim (this.2 one) fun among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact whole⟩
  | .only _ _ _ _ _ _ made _, _ => made.whole
  | .first _ is, _ | .successor _ is _, _ => (Term.count_whole is).1
/-- What a case's type gives a field is closed. -/
theorem Fielded.whole {owner : Int} {of type result : Term} {proof : Prop} {done left : Nat} : Fielded world h owner of proof done left type result → of.loose = 0 → type.loose = 0 → result.loose = 0
  | .here _, _, whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole; exact whole.1
  | .later _ rest, one, whole => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    exact rest.whole one (Nat.le_zero.mp (Term.placed_loose (fun _ among => by cases List.mem_singleton.mp among; exact one) (by simp; omega)))
/-- The type of a term is closed, where the types of its variables are. -/
theorem Typed.type_whole (closed : world.Closed) {h : Hypotheses} {t type : Term} : Typed world h t type → (∀ id held, h id = some held → held.loose = 0) → type.loose = 0
  | .free known, each => each _ _ known
  | .sort, _ | .pi .., _ => rfl
  | .constant known _, _ => by rw [Term.given_loose]; exact closed.types _ _ known
  | .apply f is _ a _, each => by
    have := is.whole closed (f.type_whole closed each)
    simp only [Term.loose, Nat.max_eq_zero_iff] at this
    exact Nat.le_zero.mp (Term.placed_loose (by simpa using a.whole) (by simp; omega))
  | .lambda (key := key) domain _ _ body, each => by
    have := Term.enclosed_loose (key := key) (Nat.le_zero.mpr (body.type_whole closed fun id held is => by
      unfold Hypotheses.with at is; split at is
      · cases is; exact domain.whole
      · exact each _ _ is))
    simp [Term.loose, domain.whole]; omega
  | .letIn _ _ _ _ body, each => body.type_whole closed each
  | .number _ known, _ => closed.counting _ known _ (by simp)
  | .text known, _ => closed.text _ known
  | .field (single := single) (levels := levels) of is _ known _ lies _ fielded, each => by
    have parameters := (Term.applied_whole.mp lies.whole).2
    refine fielded.whole of.whole (Nat.le_zero.mp (Term.placed_loose parameters ?_))
    have := Term.under_loose (t := single.type.given single.levels levels) (count := single.parameters) (depth := 0) (by rw [Term.given_loose, closed.singles _ _ known]; exact Nat.le_refl _)
    omega
#print axioms Typed.type_whole
end Language.Kernel
