/- What the rules give stays so when more variables get a type. -/
import reaching
namespace Language.Kernel
set_option maxRecDepth 100000

/-- Every variable that has a type keeps it. -/
def Later (before after : Hypotheses) : Prop := ∀ {id type}, before id = some type → after id = some type
theorem Later.here {hypotheses : Hypotheses} : Later hypotheses hypotheses := id
theorem Later.then {one two three : Hypotheses} (first : Later one two) (next : Later two three) : Later one three := fun is => next (first is)

variable {world : World} {before after : Hypotheses}
theorem Fresh.later (h : Fresh before key type terms) (more : Later before after) : Fresh after key type terms := by
  have back {term : Term} (among : term ∈ type :: terms) {other : Int} (reached : Reached after term other) : Reached before term other := by
    induction reached with
    | named at_ => exact .named at_
    | typed _ there at_ earlier =>
      obtain ⟨-, held, is⟩ := h.apart _ among _ earlier
      cases (more is).symm.trans there
      exact .typed earlier is at_
  exact ⟨fun term among other reached => let ⟨apart, held, is⟩ := h.apart term among other (back among reached); ⟨apart, held, more is⟩⟩
theorem Later.with {key : Int} {domain : Term} (more : Later before after) : Later (before.with key domain) (after.with key domain) := by
  intro id type is
  unfold Hypotheses.with at is ⊢
  by_cases same : id = key
  · rw [ite_eq_left same] at is ⊢; exact is
  · rw [ite_eq_right same] at is ⊢; exact more is
/-- A variable that has the type already. -/
theorem Hypotheses.with_known {hypotheses : Hypotheses} {key : Int} {type : Term} (is : hypotheses key = some type) : hypotheses.with key type = hypotheses := by
  funext id; unfold Hypotheses.with; split
  · next same => rw [same, is]
  · rfl
theorem Reached.later {term : Term} {id : Int} (h : Reached before term id) (more : Later before after) : Reached after term id := by
  induction h with
  | named at_ => exact .named at_
  | typed _ there at_ ih => exact .typed ih (more there) at_
theorem Term.Within.later {one other : Term} (h : one.Within before other) (more : Later before after) : one.Within after other := fun id at_ => (h id at_).later more
mutual
theorem Becomes.later {before after : Hypotheses} (h : Becomes world before one other) (more : Later before after) : Becomes world after one other := match h with
  | .here _ => .here _
  | .past s a b => .past (fun id at_ => (s id at_).later more) (a.later more) (b.later more)
  | .apply a b => .apply (a.later more) (b.later more)
  | .projection a => .projection (a.later more)
  | .beta => .beta
  | .zeta => .zeta
  | .delta a b => .delta a b
  | .iota a b c d e => .iota a b c d e
  | .field a b c d => .field a b c d
  | .lifted a b c d => .lifted a b c d
  | .induced a b c d => .induced a b c d
  | .joined a => .joined a
  | .compared a b => .compared a b
  | .none a b => .none a b
  | .next a b c => .next a b c
  | .shortcut a b c d e => .shortcut a b c d e
  | .expanded a b d e f g h => .expanded a b (d.later more) (e.later more) (f.later more) (g.later more) h
  | .only a b c d e s f g => .only a b c (d.later more) (e.later more) (s.later more) (f.later more) (g.later more)
  | .first a b => .first a b
  | .successor a b c => .successor a b c
theorem Equal.later {before after : Hypotheses} (h : Equal world before one other) (more : Later before after) : Equal world after one other := match h with
  | .here _ => .here _
  | .turned a => .turned (a.later more)
  | .computed s a b => .computed (fun id at_ => (s id at_).later more) (a.later more) (b.later more)
  | .sort a => .sort a
  | .constant a b => .constant a b
  | .apply a b => .apply (a.later more) (b.later more)
  | .projection a => .projection (a.later more)
  | .lambda a b c => .lambda (a.later more) (b.later more) (c.later more.with)
  | .pi a b c => .pi (a.later more) (b.later more) (c.later more.with)
  | .proofs a b c d => .proofs (a.later more) (b.later more) (c.later more) (d.later more)
  | .function t c s d a b => .function (t.later more) (c.later more) (s.later more) (d.later more) (a.later more) (b.later more.with)
  | .structure a b c d e f g h => .structure a b c d (e.later more) (f.later more) (g.later more) (fun place field is => (h place field is).later more)
  | .fieldless a b c d e f g s => .fieldless a b c (d.later more) (e.later more) (f.later more) (g.later more) (s.later more)
theorem Typed.later {before after : Hypotheses} (h : Typed world before term type) (more : Later before after) : Typed world after term type := match h with
  | .free a => .free (more a)
  | .sort => .sort
  | .constant a b => .constant a b
  | .apply a b s c d => .apply (a.later more) (b.later more) (s.later more) (c.later more) (d.later more)
  | .lambda a b c d => .lambda (a.later more) (b.later more) (c.later more) (d.later more.with)
  | .pi a b c d e f => .pi (a.later more) (b.later more) (c.later more) (d.later more.with) (e.later more.with) f
  | .letIn a b c d e => .letIn (a.later more) (b.later more) (c.later more) (d.later more) (e.later more)
  | .number a b => .number a b
  | .text a => .text a
  | .field a b s c d e f g => .field (a.later more) (b.later more) (s.later more) c d (e.later more) (f.later more) (g.further more)
theorem Fielded.further {before after : Hypotheses} (h : Fielded world before owner of proof done left type result) (more : Later before after) : Fielded world after owner of proof done left type result := match h with
  | .here a => .here fun is => (a is).later more
  | .later a b => .later (fun is loose => (a is loose).later more) (b.further more)
theorem Proposition.later {before after : Hypotheses} (h : Proposition world before type) (more : Later before after) : Proposition world after type := match h with
  | .is a b c => .is (a.later more) (b.later more) c
end
#print axioms Equal.later
end Language.Kernel
