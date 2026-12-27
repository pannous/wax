/- What the rules give stays so when more variables get a type. -/
import rules
namespace Language.Kernel
set_option maxRecDepth 100000

/-- Every variable that has a type keeps it. -/
def Later (before after : Hypotheses) : Prop := ∀ {id type}, before id = some type → after id = some type
theorem Later.here {hypotheses : Hypotheses} : Later hypotheses hypotheses := id
theorem Later.then {one two three : Hypotheses} (first : Later one two) (next : Later two three) : Later one three := fun is => next (first is)

variable {world : World} {before after : Hypotheses}
theorem Fresh.later (h : Fresh before key type terms) (more : Later before after) : Fresh after key type terms :=
  ⟨more h.typed, h.own, h.unnamed, fun term is other named => let ⟨held, typed, apart⟩ := h.untyped term is other named; ⟨held, more typed, apart⟩⟩
mutual
theorem Equal.later (h : Equal world before one other) (more : Later before after) : Equal world after one other := match h with
  | .here _ => .here _
  | .turned a => .turned (a.later more)
  | .past a b => .past (a.later more) (b.later more)
  | .sort a => .sort a
  | .constant a b => .constant a b
  | .apply a b => .apply (a.later more) (b.later more)
  | .projection a => .projection (a.later more)
  | .lambda a b c => .lambda (a.later more) (b.later more) (c.later more)
  | .pi a b c => .pi (a.later more) (b.later more) (c.later more)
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
  | .proofs a b c d => .proofs (a.later more) (b.later more) (c.later more) (d.later more)
  | .function a b => .function (a.later more) (b.later more)
  | .structure a b c d e f g h => .structure a b c d (e.later more) (f.later more) (g.later more) (fun place field is => (h place field is).later more)
  | .expanded a b d e f g h => .expanded a b (d.later more) (e.later more) (f.later more) (g.later more) h
  | .fieldless a b c d e f g => .fieldless a b c (d.later more) (e.later more) (f.later more) (g.later more)
  | .only a b c d e f g => .only a b c (d.later more) (e.later more) (f.later more) (g.later more)
theorem Typed.later (h : Typed world before term type) (more : Later before after) : Typed world after term type := match h with
  | .free a => .free (more a)
  | .sort => .sort
  | .constant a b => .constant a b
  | .apply a b c d => .apply (a.later more) (b.later more) (c.later more) (d.later more)
  | .lambda a b c d => .lambda (a.later more) (b.later more) (c.later more) (d.later more)
  | .pi a b c d e f => .pi (a.later more) (b.later more) (c.later more) (d.later more) (e.later more) f
  | .letIn a b c d e => .letIn (a.later more) (b.later more) (c.later more) (d.later more) (e.later more)
  | .number a b => .number a b
  | .text a => .text a
  | .field a b c d e f g => .field (a.later more) (b.later more) c d (e.later more) (f.later more) (g.further more)
theorem Fielded.further (h : Fielded world before owner of proof done left type result) (more : Later before after) : Fielded world after owner of proof done left type result := match h with
  | .here a => .here fun is => (a is).later more
  | .later a b => .later (fun is loose => (a is loose).later more) (b.further more)
theorem Proposition.later (h : Proposition world before type) (more : Later before after) : Proposition world after type := match h with
  | .is a b c => .is (a.later more) (b.later more) c
end
#print axioms Equal.later
end Language.Kernel
