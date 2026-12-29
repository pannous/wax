/- What is judged does not depend on what the variables are called: each judgement of the rules holds of its terms with their variables called otherwise, two never the same. So what is found with some variables is found with any others, and with them put back under their binders. -/
import rules_taken
namespace Language.Kernel

/-- The same term with its variables called otherwise. -/
def Term.called (new : Int → Int) : Term → Term
  | .free id => .free (new id)
  | .apply a b => .apply (a.called new) (b.called new)
  | .lambda a b => .lambda (a.called new) (b.called new)
  | .pi a b => .pi (a.called new) (b.called new)
  | .letIn a b c => .letIn (a.called new) (b.called new) (c.called new)
  | .projection owner field of => .projection owner field (of.called new)
  | term => term
section
variable {new : Int → Int} {values : List Term}
theorem called_placed : ∀ {t : Term} {depth : Nat}, (t.placed values depth).called new = (t.called new).placed (values.map (·.called new)) depth := by
  intro t
  induction t with
  | bound index =>
    intro depth
    simp only [Term.placed, Term.called, List.length_map]
    split
    · rfl
    split
    · rw [List.getElem?_map]; cases values[values.length - 1 - (index - depth)]? <;> rfl
    · rfl
  | _ => intro depth; simp_all [Term.placed, Term.called]
theorem called_read {t : Term} {key : Int} : (t.read key).called new = (t.called new).read (new key) := called_placed
theorem called_levels {names : List String} {levels : List Level} : ∀ {t : Term}, (t.given names levels).called new = (t.called new).given names levels := by
  intro t; induction t <;> simp_all [Term.given, Term.called]
theorem called_enclosed (apart : ∀ a b, new a = new b → a = b) {key : Int} : ∀ {t : Term} {depth : Nat}, (t.enclosed key false depth).called new = (t.called new).enclosed (new key) false depth := by
  intro t
  induction t with
  | free id =>
    intro depth
    by_cases is : id = key
    · subst is; simp [Term.enclosed, Term.called]
    · simp only [Term.enclosed, Term.called, is, false_and, ↓reduceIte]; rw [ite_eq_right (fun same => is (apart _ _ same.1))]
  | _ => intro depth; simp_all [Term.enclosed, Term.called]
theorem called_under : ∀ {count : Nat} {t : Term}, (t.under count).called new = (t.called new).under count := by
  intro count
  induction count with
  | zero => intro t; cases t <;> rfl
  | succ count ih => intro t; cases t <;> first | exact ih | rfl
theorem called_applied {f : Term} : (f.applied values).called new = (f.called new).applied (values.map (·.called new)) := by
  induction values generalizing f with
  | nil => rfl
  | cons one rest ih => exact ih (f := .apply f one)
theorem called_count {t : Term} : (t.called new).count = t.count := by cases t <;> rfl
theorem called_loose : ∀ {t : Term}, (t.called new).loose = t.loose := by intro t; induction t <;> simp_all [Term.called, Term.loose]
/-- One that names no variable stays as it is. -/
theorem called_none : ∀ {t : Term}, t.frees = [] → t.called new = t := by
  intro t; induction t <;> simp_all [Term.called, Term.frees]
theorem called_frees {id : Int} : ∀ {t : Term}, id ∈ (t.called new).frees ↔ ∃ old ∈ t.frees, new old = id := by
  intro t; induction t <;> simp_all [Term.called, Term.frees, or_and_right, exists_or, eq_comm]
theorem called_back {old : Int → Int} (back : ∀ id, old (new id) = id) : ∀ {t : Term}, (t.called new).called old = t := by
  intro t; induction t <;> simp_all [Term.called]
end
/-- What is declared names no variable. -/
structure World.Nameless (world : World) : Prop where
  types : ∀ id declared, world.declared id = some declared → declared.type.frees = []
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.frees = []
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, rule.frees = []
  counting : ∀ counting, world.counting = some counting → counting.number.frees = [] ∧ counting.zero.frees = [] ∧ counting.successor.frees = [] ∧ counting.yes.frees = [] ∧ counting.no.frees = []
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.frees = [] ∧ negative.frees = []
  truths : ∀ yes no, world.truths = some (yes, no) → yes.frees = [] ∧ no.frees = []
  text : ∀ type, world.text = some type → type.frees = []
  singles : ∀ id single, world.single id = some single → single.type.frees = []
/-- One name for each, and back. -/
structure Calls (new old : Int → Int) : Prop where
  back : ∀ id, old (new id) = id
  forth : ∀ id, new (old id) = id
/-- The variables' types, called so. -/
def Hypotheses.called (new old : Int → Int) (h : Hypotheses) : Hypotheses := fun id => (h (old id)).map (·.called new)
section
variable {world : World} {new old : Int → Int} (calls : Calls new old)
include calls
theorem Calls.apart (a b : Int) (same : new a = new b) : a = b := by rw [← calls.back a, same, calls.back]
theorem called_known {h : Hypotheses} {key : Int} {type : Term} (known : h key = some type) : h.called new old (new key) = some (type.called new) := by simp [Hypotheses.called, calls.back, known]
theorem called_with {h : Hypotheses} {key : Int} {type : Term} : (h.with key type).called new old = (h.called new old).with (new key) (type.called new) := by
  funext id
  by_cases is : old id = key
  · have : id = new key := by rw [← is, calls.forth]
    simp only [Hypotheses.called, Hypotheses.with]; rw [ite_eq_left is, ite_eq_left this]; rfl
  · have : id ≠ new key := fun same => is (by rw [same, calls.back])
    simp only [Hypotheses.called, Hypotheses.with]; rw [ite_eq_right is, ite_eq_right this]
theorem called_reached {h : Hypotheses} {t : Term} {id : Int} (reached : Reached h t id) : Reached (h.called new old) (t.called new) (new id) := by
  induction reached with
  | named at_ => exact .named (called_frees.mpr ⟨_, at_, rfl⟩)
  | typed _ there at_ ih => exact .typed ih (called_known calls there) (called_frees.mpr ⟨_, at_, rfl⟩)
theorem reached_called {h : Hypotheses} {t : Term} {id : Int} (reached : Reached (h.called new old) (t.called new) id) : Reached h t (old id) := by
  induction reached with
  | named at_ => obtain ⟨_, inside, rfl⟩ := called_frees.mp at_; rw [calls.back]; exact .named inside
  | typed _ there at_ ih =>
    obtain ⟨type, is, rfl⟩ := Option.map_eq_some_iff.mp there
    obtain ⟨_, inside, rfl⟩ := called_frees.mp at_
    rw [calls.back]; exact .typed ih is inside
theorem called_all {h : Hypotheses} {one next : Term} (all : ∀ id ∈ next.frees, Reached h one id) : ∀ id ∈ (next.called new).frees, Reached (h.called new old) (one.called new) id := fun _ at_ => by
  obtain ⟨_, inside, rfl⟩ := called_frees.mp at_; exact called_reached calls (all _ inside)
theorem called_fresh {h : Hypotheses} {key : Int} {type : Term} {terms : List Term} (fresh : Fresh h key type terms) : Fresh (h.called new old) (new key) (type.called new) (terms.map (·.called new)) where
  apart term among other reached := by
    obtain ⟨term, inside, rfl⟩ : ∃ one ∈ type :: terms, one.called new = term := List.mem_map.mp (by simpa using among)
    obtain ⟨apart, held, is⟩ := fresh.apart term inside _ (reached_called calls reached)
    exact ⟨fun same => apart (by rw [same, calls.back]), _, by rw [← calls.forth other]; exact called_known calls is⟩
omit calls in
theorem called_gives {counting : Counting} {signs : Option (Term × Term)} (whole : counting.yes.frees = [] ∧ counting.no.frees = []) (signed : ∀ natural negative, signs = some (natural, negative) → natural.frees = [] ∧ negative.frees = []) {shortcut : Shortcut} {a b : Nat} {result : Term} (gives : shortcut.Gives counting signs a b result) : shortcut.Gives counting signs a b (result.called new) := by
  cases gives with
  | sum is => exact .sum (called_count.trans is)
  | difference is => exact .difference (called_count.trans is)
  | product is => exact .product (called_count.trans is)
  | power is => exact .power (called_count.trans is)
  | quotient is => exact .quotient (called_count.trans is)
  | rest is => exact .rest (called_count.trans is)
  | same is => rw [called_none whole.1]; exact .same is
  | unlike is => rw [called_none whole.2]; exact .unlike is
  | within is => rw [called_none whole.1]; exact .within is
  | above is => rw [called_none whole.2]; exact .above is
  | whole known low is => rw [Term.called, called_none (signed _ _ known).1]; exact .whole known low (called_count.trans is)
  | below known low is => rw [Term.called, called_none (signed _ _ known).2]; exact .below known low (called_count.trans is)
end
variable {world : World} {new old : Int → Int}
mutual
theorem Becomes.called (nameless : world.Nameless) (calls : Calls new old) {h : Hypotheses} {one other : Term} (is : Becomes world h one other) : Becomes world (h.called new old) (one.called new) (other.called new) := match is with
  | .here _ => .here _
  | .past s a b => .past (called_all calls s) (a.called nameless calls) (b.called nameless calls)
  | .apply a b => .apply (a.called nameless calls) (b.called nameless calls)
  | .projection a => .projection (a.called nameless calls)
  | .beta => by rw [called_placed]; exact .beta
  | .zeta => by rw [called_placed]; exact .zeta
  | .delta a b => by rw [called_levels, called_none (nameless.values _ _ _ a rfl)]; exact .delta a b
  | .iota a b c d e => by
    simp only [called_applied, List.map_append, List.map_take, List.map_cons, List.map_nil]
    rw [called_levels, called_none (nameless.rules _ _ _ a rfl _ (List.mem_of_getElem? e))]
    exact .iota a (by simpa using b) c (by simpa using d) e
  | .field a b c d => by
    simp only [Term.called, called_applied, List.map_append]
    exact .field a (by simpa using b) (by simpa using c) (by rw [List.getElem?_map, d]; rfl)
  | .lifted a b c d => by
    simp only [Term.called, called_applied, List.map_append, List.map_cons, List.map_nil]
    exact .lifted a b (by simpa using c) (by rw [List.getElem?_map, d]; rfl)
  | .induced a b c d => by
    simp only [Term.called, called_applied, List.map_append, List.map_cons, List.map_nil]
    exact .induced a b (by simpa using c) (by rw [List.getElem?_map, d]; rfl)
  | .joined a => .joined a
  | .compared (one := one) (other := other) a b => by
    have := Becomes.compared (hypotheses := h.called new old) (levels := ‹_›) (one := one) (other := other) a b
    split at this <;> simp_all [Term.called, called_none, nameless.truths _ _ b]
  | .none a b => by rw [called_none (nameless.counting _ a).2.1]; exact .none a (called_count.trans b)
  | .next a b c => by rw [Term.called, called_none (nameless.counting _ a).2.2.1]; exact .next a (called_count.trans b) (called_count.trans c)
  | .shortcut a b c d e => .shortcut a b (called_count.trans c) (called_count.trans d) (called_gives (nameless.counting _ b).2.2.2 (fun _ _ is => nameless.signs _ _ is) e)
  | .expanded a b c d e f g => by
    have d := d.called nameless calls; have e := e.called nameless calls
    simp only [called_applied, List.map_append, List.map_map] at d e ⊢
    exact .expanded a b (c.called nameless calls) d e (f.called nameless calls) g
  | .only a b c d e s f g => by
    have e := e.called nameless calls; have s := called_all calls s; have f := f.called nameless calls
    rw [called_applied] at e s f ⊢
    exact .only a b c (d.called nameless calls) e s f (g.called nameless calls)
  | .first a b => by rw [called_none (nameless.counting _ a).2.1]; exact .first a (called_count.trans b)
  | .successor a b c => by rw [Term.called, called_none (nameless.counting _ a).2.2.1]; exact .successor a (called_count.trans b) (called_count.trans c)
theorem Equal.called (nameless : world.Nameless) (calls : Calls new old) {h : Hypotheses} {one other : Term} (is : Equal world h one other) : Equal world (h.called new old) (one.called new) (other.called new) := match is with
  | .here _ => .here _
  | .turned a => .turned (a.called nameless calls)
  | .computed s a b => .computed (called_all calls s) (a.called nameless calls) (b.called nameless calls)
  | .sort a => .sort a
  | .constant a b => .constant a b
  | .apply a b => .apply (a.called nameless calls) (b.called nameless calls)
  | .projection a => .projection (a.called nameless calls)
  | .lambda a b c => .lambda (a.called nameless calls) (called_fresh calls b) (by have := c.called nameless calls; rwa [called_with calls, called_read, called_read] at this)
  | .pi a b c => .pi (a.called nameless calls) (called_fresh calls b) (by have := c.called nameless calls; rwa [called_with calls, called_read, called_read] at this)
  | .proofs a b c d => .proofs (a.called nameless calls) (b.called nameless calls) (c.called nameless calls) (d.called nameless calls)
  | .function t c s d a b => .function (t.called nameless calls) (c.called nameless calls) (called_all calls s) (d.called nameless calls) (called_fresh calls a) (by have := b.called nameless calls; rwa [called_with calls, called_read] at this)
  | .structure a b c d e f g each => by
    have e := e.called nameless calls
    rw [called_applied, List.map_append] at e ⊢
    exact .structure a b (by simpa using c) (by simpa using d) e (f.called nameless calls) (g.called nameless calls) fun place field there => by
      rw [List.getElem?_map] at there
      obtain ⟨field, is, rfl⟩ := Option.map_eq_some_iff.mp there
      exact (each place field is).called nameless calls
  | .fieldless a b c d e f g s => by
    have g := g.called nameless calls; have s := called_all calls s
    rw [called_applied] at g s
    exact .fieldless a b c (d.called nameless calls) (e.called nameless calls) (f.called nameless calls) g s
/-- A term called otherwise has its type, called so too. -/
theorem Typed.called (nameless : world.Nameless) (calls : Calls new old) {h : Hypotheses} {term type : Term} (is : Typed world h term type) : Typed world (h.called new old) (term.called new) (type.called new) := match is with
  | .free a => .free (called_known calls a)
  | .sort => .sort
  | .constant a b => by rw [called_levels, called_none (nameless.types _ _ a)]; exact .constant a b
  | .apply a b s c d => by rw [called_placed]; exact .apply (a.called nameless calls) (b.called nameless calls) (called_all calls s) (c.called nameless calls) (d.called nameless calls)
  | .lambda a b c d => by
    rw [Term.called, Term.called, called_enclosed calls.apart]
    exact .lambda (a.called nameless calls) (b.called nameless calls) (called_fresh calls c) (by have := d.called nameless calls; rwa [called_with calls, called_read] at this)
  | .pi a b c d e f => .pi (a.called nameless calls) (b.called nameless calls) (called_fresh calls c) (by have := d.called nameless calls; rwa [called_with calls, called_read] at this) (by have := e.called nameless calls; rwa [called_with calls] at this) f
  | .letIn a b c d e => .letIn (a.called nameless calls) (b.called nameless calls) (c.called nameless calls) (d.called nameless calls) (by have := e.called nameless calls; rwa [called_placed] at this)
  | .number a b => by rw [called_none (nameless.counting _ b).1]; exact .number (called_count.trans a) b
  | .text a => by rw [called_none (nameless.text _ a)]; exact .text a
  | .field a b s c d e f g => by
    have b := b.called nameless calls; have s := called_all calls s; have e := e.called nameless calls; have g := g.called nameless calls
    rw [called_applied] at b s e
    rw [called_placed, called_under, called_levels, called_none (nameless.singles _ _ c)] at g
    exact .field (a.called nameless calls) b s c (by simpa using d) e (f.called nameless calls) g
theorem Fielded.called (nameless : world.Nameless) (calls : Calls new old) {h : Hypotheses} {owner : Int} {of type result : Term} {proof : Prop} {done left : Nat} (is : Fielded world h owner of proof done left type result) : Fielded world (h.called new old) owner (of.called new) proof done left (type.called new) (result.called new) := match is with
  | .here a => .here fun is => (a is).called nameless calls
  | .later a b => .later (fun is loose => (a is (by rwa [called_loose] at loose)).called nameless calls) (by have := b.called nameless calls; rwa [called_placed] at this)
theorem Proposition.called (nameless : world.Nameless) (calls : Calls new old) {h : Hypotheses} {type : Term} (is : Proposition world h type) : Proposition world (h.called new old) (type.called new) := match is with
  | .is a b c => .is (a.called nameless calls) (b.called nameless calls) c
end
#print axioms Typed.called
end Language.Kernel
