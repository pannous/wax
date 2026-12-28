/- A judgement needs no variable that its terms do not reach: what is found beside many supposed variables holds beside those alone. -/
import rules
namespace Language.Kernel
open Language.Forms
open Classical
variable {world : World}

/-! ### The variables a term names, through what is done with it -/

theorem frees_applied {function : Term} {arguments : List Term} {id : Int} : id ∈ (function.applied arguments).frees ↔ id ∈ function.frees ∨ ∃ argument ∈ arguments, id ∈ argument.frees := by
  unfold Term.applied
  induction arguments generalizing function with
  | nil => simp
  | cons first rest ih => rw [List.foldl_cons, ih]; simp [Term.frees, or_assoc]
theorem frees_given {term : Term} {names : List String} {levels : List Level} : (term.given names levels).frees = term.frees := by
  induction term <;> simp_all [Term.given, Term.frees]
theorem frees_placed_all {values : List Term} {id : Int} {term : Term} : ∀ {depth}, id ∈ (term.placed values depth).frees → id ∈ term.frees ∨ ∃ value ∈ values, id ∈ value.frees := by
  induction term with
  | bound index =>
    intro depth h
    simp only [Term.placed] at h
    split at h
    · simp [Term.frees] at h
    · split at h
      · next low =>
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
        exact .inr ⟨_, List.getElem_mem _, h⟩
      · simp [Term.frees] at h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth h; simp only [Term.placed, Term.frees, List.mem_append] at h ⊢
    exact h.elim (fun h => (ih h).imp .inl _root_.id) (fun h => (jh h).imp .inr _root_.id)
  | letIn _ _ _ ih jh kh =>
    intro depth h; simp only [Term.placed, Term.frees, List.mem_append] at h ⊢
    exact h.elim (·.elim (fun h => (ih h).imp (.inl ∘ .inl) _root_.id) (fun h => (jh h).imp (.inl ∘ .inr) _root_.id)) (fun h => (kh h).imp .inr _root_.id)
  | projection _ _ _ ih => exact fun h => ih h
  | _ => exact fun h => .inl h
theorem frees_enclosed {id other : Int} {term : Term} : ∀ {depth}, other ∈ (term.enclosed id false depth).frees → other ∈ term.frees ∧ other ≠ id := by
  induction term with
  | free held =>
    intro depth h
    simp only [Term.enclosed] at h
    split at h
    · simp [Term.frees] at h
    · next apart => simp only [Term.frees, List.mem_singleton] at h ⊢; subst h; exact ⟨rfl, fun is => apart ⟨is, trivial⟩⟩
  | constant => intro depth h; simp [Term.enclosed, Term.frees] at h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth h; simp only [Term.enclosed, Term.frees, List.mem_append] at h ⊢
    exact h.elim (fun h => ⟨.inl (ih h).1, (ih h).2⟩) (fun h => ⟨.inr (jh h).1, (jh h).2⟩)
  | letIn _ _ _ ih jh kh =>
    intro depth h; simp only [Term.enclosed, Term.frees, List.mem_append] at h ⊢
    exact h.elim (·.elim (fun h => ⟨.inl (.inl (ih h).1), (ih h).2⟩) (fun h => ⟨.inl (.inr (jh h).1), (jh h).2⟩)) (fun h => ⟨.inr (kh h).1, (kh h).2⟩)
  | projection _ _ _ ih => exact fun h => ih h
  | _ => intro depth h; simp [Term.enclosed, Term.frees] at h
theorem frees_under {term : Term} : ∀ {count}, (term.under count).frees ⊆ term.frees := by
  intro count id
  induction count generalizing term with
  | zero => cases term <;> exact fun h => h
  | succ count ih =>
    cases term with
    | pi => exact fun h => by simp only [Term.frees, List.mem_append]; exact .inr (ih h)
    | _ => exact fun h => h
theorem Term.count_bare {term : Term} {n : Nat} (is : term.count = some n) : term.frees = [] := by cases term <;> simp_all [Term.count, Term.frees]

/-! ### Fewer variables supposed -/

/-- The hypotheses of these variables alone. -/
noncomputable def Hypotheses.only (hypotheses : Hypotheses) (some_ : Int → Prop) : Hypotheses := fun id => if some_ id then hypotheses id else none
/-- With a variable, those its type names. -/
def Closed (hypotheses : Hypotheses) (some_ : Int → Prop) : Prop := ∀ id type, some_ id → hypotheses id = some type → ∀ other ∈ type.frees, some_ other
/-- What is declared names no free variable. -/
structure World.Bare (world : World) : Prop where
  types : ∀ id declared, world.declared id = some declared → declared.type.frees = []
  structures : ∀ id single, world.single id = some single → single.type.frees = []
  literals : ∀ type, world.text = some type → type.frees = []
  counting : ∀ counting, world.counting = some counting → counting.number.frees = []

variable {hypotheses : Hypotheses} {some_ : Int → Prop}
def Inside (some_ : Int → Prop) (term : Term) : Prop := ∀ id ∈ term.frees, some_ id
theorem Reached.stays {id : Int} {term : Term} (closed : Closed hypotheses some_) (h : Inside some_ term) (is : Reached hypotheses term id) : some_ id ∧ Reached (hypotheses.only some_) term id := by
  induction is with
  | named at_ => exact ⟨h _ at_, .named at_⟩
  | typed _ there at_ ih => exact ⟨closed _ _ ih.1 there _ at_, .typed ih.2 (by simp [Hypotheses.only, ih.1, there]) at_⟩
/-- What an inside term reaches lies inside, and is reached by the hypotheses inside alone. -/
theorem Inside.within {one other : Term} (h : Inside some_ other) (closed : Closed hypotheses some_) (is : one.Within hypotheses other) : Inside some_ one ∧ one.Within (hypotheses.only some_) other :=
  ⟨fun id at_ => ((is id at_).stays closed h).1, fun id at_ => ((is id at_).stays closed h).2⟩
theorem Inside.bare {term : Term} (is : term.frees = []) : Inside some_ term := fun id at_ => by simp [is] at at_
theorem Inside.pair {a b : Term} : Inside some_ (.apply a b) ↔ Inside some_ a ∧ Inside some_ b := ⟨fun h => ⟨fun id at_ => h id (by simp [Term.frees, at_]), fun id at_ => h id (by simp [Term.frees, at_])⟩, fun h id at_ => by simp only [Term.frees, List.mem_append] at at_; exact at_.elim (h.1 id) (h.2 id)⟩
theorem Inside.placed {term : Term} {values : List Term} {depth : Nat} (h : Inside some_ term) (all : ∀ value ∈ values, Inside some_ value) : Inside some_ (term.placed values depth) := fun id at_ => (frees_placed_all at_).elim (h id) fun ⟨value, among, at_⟩ => all value among id at_
theorem Inside.applied {function : Term} {arguments : List Term} : Inside some_ (function.applied arguments) ↔ Inside some_ function ∧ ∀ argument ∈ arguments, Inside some_ argument :=
  ⟨fun h => ⟨fun id at_ => h id (frees_applied.mpr (.inl at_)), fun argument among id at_ => h id (frees_applied.mpr (.inr ⟨argument, among, at_⟩))⟩, fun h id at_ => (frees_applied.mp at_).elim (h.1 id) fun ⟨argument, among, at_⟩ => h.2 argument among id at_⟩
/-- Under a binder the binder's variable is one more. -/
def or_this (some_ : Int → Prop) (key : Int) : Int → Prop := fun id => id = key ∨ some_ id
theorem Inside.more {term : Term} {key : Int} (h : Inside some_ term) : Inside (or_this some_ key) term := fun id at_ => .inr (h id at_)
theorem Inside.read {term : Term} {key : Int} (h : Inside some_ term) : Inside (or_this some_ key) (term.read key) := h.more.placed fun value among id at_ => by obtain rfl := List.mem_singleton.mp among; simp only [Term.frees, List.mem_singleton] at at_; exact .inl at_
theorem Closed.more {key : Int} {domain : Term} (h : Closed hypotheses some_) (is : Inside some_ domain) : Closed (hypotheses.with key domain) (or_this some_ key) := by
  intro id type among there other at_
  unfold Hypotheses.with at there
  split at there
  · cases there; exact .inr (is other at_)
  · next apart => exact .inr (h id type (among.resolve_left apart) there other at_)
theorem only_with {key : Int} {domain : Term} : (hypotheses.with key domain).only (or_this some_ key) = (hypotheses.only some_).with key domain := by
  funext id; unfold Hypotheses.only Hypotheses.with or_this; by_cases is : id = key <;> simp [is]
theorem Fresh.only {key : Int} {domain : Term} {terms : List Term} (h : Fresh hypotheses key domain terms) (closed : Closed hypotheses some_) (own : Inside some_ domain) (all : ∀ term ∈ terms, Inside some_ term) : Fresh (hypotheses.only some_) key domain terms := by
  have back {term : Term} (inside : Inside some_ term) {other : Int} (reached : Reached (hypotheses.only some_) term other) : some_ other ∧ Reached hypotheses term other := by
    induction reached with
    | named at_ => exact ⟨inside _ at_, .named at_⟩
    | typed _ there at_ earlier =>
      simp only [Hypotheses.only, earlier.1, ite_true] at there
      exact ⟨closed _ _ earlier.1 there _ at_, .typed earlier.2 there at_⟩
  refine ⟨fun term among other reached => ?_⟩
  obtain ⟨inside, reached⟩ := back (List.forall_mem_cons.mpr ⟨own, all⟩ term among) reached
  obtain ⟨apart, held, is⟩ := h.apart term among other reached
  exact ⟨apart, held, by simp [Hypotheses.only, inside, is]⟩
theorem both_so {a b : Term} {P : Term → Prop} (one : P a) (other : P b) : ∀ term ∈ [a, b], P term := by simp [one, other]

theorem parts {a b : Term} (h : ∀ id ∈ a.frees ++ b.frees, some_ id) : Inside some_ a ∧ Inside some_ b := ⟨fun id at_ => h id (List.mem_append_left _ at_), fun id at_ => h id (List.mem_append_right _ at_)⟩
theorem parts3 {a b c : Term} (h : ∀ id ∈ a.frees ++ b.frees ++ c.frees, some_ id) : Inside some_ a ∧ Inside some_ b ∧ Inside some_ c :=
  ⟨fun id at_ => h id (List.mem_append_left _ (List.mem_append_left _ at_)), fun id at_ => h id (List.mem_append_left _ (List.mem_append_right _ at_)), fun id at_ => h id (List.mem_append_right _ at_)⟩
mutual
theorem Becomes.alone (bare : world.Bare) {hypotheses : Hypotheses} {some_ : Int → Prop} {one other : Term} (h : Becomes world hypotheses one other) (closed : Closed hypotheses some_) (left : Inside some_ one) (right : Inside some_ other) : Becomes world (hypotheses.only some_) one other := match h with
  | .here _ => .here _
  | .past s a b =>
    have mid := fun id at_ => ((s id at_).stays closed left).1
    .past (fun id at_ => ((s id at_).stays closed left).2) (a.alone bare closed left mid) (b.alone bare closed mid right)
  | .apply a b => .apply (a.alone bare closed (parts left).1 (parts right).1) (b.alone bare closed (parts left).2 (parts right).2)
  | .projection a => .projection (a.alone bare closed left right)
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
  | .expanded a b c d e f g =>
    have c' := c.alone bare closed left
    have owner := Inside.applied.mpr ⟨Inside.bare rfl, fun argument among => (Inside.applied.mp right).2 argument (List.mem_append_left _ among)⟩
    have e' := e.alone bare closed owner
    .expanded a b c'.1 (d.alone bare closed c'.2 owner) e'.1 (f.alone bare closed e'.2 (Inside.bare rfl)) g
  | .only a b c d e s f g =>
    have d' := d.alone bare closed left; have f' := f.alone bare closed right
    .only a b c d'.1 (e.alone bare closed d'.2 (d'.2.within closed s).1) (d'.2.within closed s).2 f'.1 (g.alone bare closed f'.2 d'.2)
  | .first a b => .first a b
  | .successor a b c => .successor a b c
theorem Equal.alone (bare : world.Bare) {hypotheses : Hypotheses} {some_ : Int → Prop} {one other : Term} (h : Equal world hypotheses one other) (closed : Closed hypotheses some_) (left : Inside some_ one) (right : Inside some_ other) : Equal world (hypotheses.only some_) one other := match h with
  | .here _ => .here _
  | .turned a => .turned (a.alone bare closed right left)
  | .computed s a b =>
    have mid := fun id at_ => ((s id at_).stays closed left).1
    .computed (fun id at_ => ((s id at_).stays closed left).2) (a.alone bare closed left mid) (b.alone bare closed mid right)
  | .sort a => .sort a
  | .constant a b => .constant a b
  | .apply a b => .apply (a.alone bare closed (parts left).1 (parts right).1) (b.alone bare closed (parts left).2 (parts right).2)
  | .projection a => .projection (a.alone bare closed left right)
  | .lambda a b c =>
    have ⟨domain, body⟩ := parts left; have ⟨domain', body'⟩ := parts right
    .lambda (a.alone bare closed domain domain') (b.only closed domain (both_so body body')) (only_with ▸ c.alone bare (closed.more domain) body.read body'.read)
  | .pi a b c =>
    have ⟨domain, body⟩ := parts left; have ⟨domain', body'⟩ := parts right
    .pi (a.alone bare closed domain domain') (b.only closed domain (both_so body body')) (only_with ▸ c.alone bare (closed.more domain) body.read body'.read)
  | .proofs a b c d =>
    have b' := b.alone bare closed left; have c' := c.alone bare closed right
    .proofs (a.alone bare closed b'.2) b'.1 c'.1 (d.alone bare closed b'.2 c'.2)
  | .function t c s d a b =>
    have ⟨domain, body⟩ := parts left
    have t' := t.alone bare closed right; have ⟨pi, s⟩ := t'.2.within closed s
    .function t'.1 (c.alone bare closed t'.2 pi) s (d.alone bare closed domain (parts pi).1) (a.only closed domain (both_so body right)) (only_with ▸ b.alone bare (closed.more domain) body.read (Inside.pair.mpr ⟨right.more, fun id at_ => by simp only [Term.frees, List.mem_singleton] at at_; exact .inl at_⟩))
  | .structure a b c d e f g h =>
    have e' := e.alone bare closed left; have f' := f.alone bare closed right
    .structure a b c d e'.1 f'.1 (g.alone bare closed e'.2 f'.2) fun place field is => (h place field is).alone bare closed ((Inside.applied.mp left).2 field (List.mem_append_right _ (List.mem_of_getElem? is))) right
  | .fieldless a b c d e f g s =>
    have d' := d.alone bare closed left; have e' := e.alone bare closed right
    .fieldless a b c d'.1 e'.1 (f.alone bare closed d'.2 e'.2) (g.alone bare closed d'.2 (d'.2.within closed s).1) (d'.2.within closed s).2
/-- Its variables' types supposed alone, a term has the type still, and that names none beside them. -/
theorem Typed.alone (bare : world.Bare) {hypotheses : Hypotheses} {some_ : Int → Prop} {term type : Term} (h : Typed world hypotheses term type) (closed : Closed hypotheses some_) (named : Inside some_ term) : Typed world (hypotheses.only some_) term type ∧ Inside some_ type := match h with
  | .free a => have among := named _ (by simp [Term.frees]); ⟨.free (by simp [Hypotheses.only, among, a]), closed _ _ among a⟩
  | .sort => ⟨.sort, Inside.bare rfl⟩
  | .constant a b => ⟨.constant a b, Inside.bare (by rw [frees_given]; exact bare.types _ _ a)⟩
  | .apply a b s c d =>
    have a' := a.alone bare closed (parts named).1; have argument := (parts named).2; have c' := c.alone bare closed argument
    have ⟨pi, s⟩ := a'.2.within closed s
    ⟨.apply a'.1 (b.alone bare closed a'.2 pi) s c'.1 (d.alone bare closed c'.2 (parts pi).1), (parts pi).2.placed fun value among => by obtain rfl := List.mem_singleton.mp among; exact argument⟩
  | .lambda (key := key) a b c d =>
    have ⟨domain, body⟩ := parts named
    have a' := a.alone bare closed domain; have d' := d.alone bare (closed.more domain) body.read
    ⟨.lambda a'.1 (b.alone bare closed a'.2 (Inside.bare rfl)) (c.only closed domain (by simpa using body)) (only_with ▸ d'.1), fun id at_ => by
      simp only [Term.frees, List.mem_append] at at_
      exact at_.elim (domain id) fun at_ => (d'.2 id (frees_enclosed at_).1).resolve_left (frees_enclosed at_).2⟩
  | .pi a b c d e f =>
    have ⟨domain, body⟩ := parts named
    have a' := a.alone bare closed domain; have d' := d.alone bare (closed.more domain) body.read
    ⟨.pi a'.1 (b.alone bare closed a'.2 (Inside.bare rfl)) (c.only closed domain (by simpa using body)) (only_with ▸ d'.1) (only_with ▸ e.alone bare (closed.more domain) d'.2 (Inside.bare rfl)) f, Inside.bare rfl⟩
  | .letIn a b c d e =>
    have ⟨type, value, body⟩ := parts3 named
    have a' := a.alone bare closed type; have c' := c.alone bare closed value
    have e' := e.alone bare closed (body.placed fun value_ among => by obtain rfl := List.mem_singleton.mp among; exact value)
    ⟨.letIn a'.1 (b.alone bare closed a'.2 (Inside.bare rfl)) c'.1 (d.alone bare closed c'.2 type) e'.1, e'.2⟩
  | .number a b => ⟨.number a b, Inside.bare (bare.counting _ b)⟩
  | .text a => ⟨.text a, Inside.bare (bare.literals _ a)⟩
  | .field a b s c d e f g =>
    have a' := a.alone bare closed named; have ⟨owner, s⟩ := a'.2.within closed s
    have e' := e.alone bare closed owner
    have g' := g.alone bare closed (Inside.placed (fun id at_ => Inside.bare (by rw [frees_given]; exact bare.structures _ _ c) id (frees_under at_)) (Inside.applied.mp owner).2) named
    ⟨.field a'.1 (b.alone bare closed a'.2 owner) s c d e'.1 (f.alone bare closed e'.2 (Inside.bare rfl)) g'.1, g'.2⟩
theorem Fielded.alone (bare : world.Bare) {hypotheses : Hypotheses} {some_ : Int → Prop} {owner : Int} {of type result : Term} {proof : Prop} {done left : Nat} (h : Fielded world hypotheses owner of proof done left type result) (closed : Closed hypotheses some_) (named : Inside some_ type) (value : Inside some_ of) :
    Fielded world (hypotheses.only some_) owner of proof done left type result ∧ Inside some_ result := match h with
  | .here a => have domain := (parts named).1; ⟨.here fun is => (a is).alone bare closed domain, domain⟩
  | .later a b =>
    have b' := b.alone bare closed ((parts named).2.placed fun value_ among => by obtain rfl := List.mem_singleton.mp among; exact value) value
    ⟨.later (fun is loose => (a is loose).alone bare closed (parts named).1) b'.1, b'.2⟩
theorem Proposition.alone (bare : world.Bare) {hypotheses : Hypotheses} {some_ : Int → Prop} {type : Term} (h : Proposition world hypotheses type) (closed : Closed hypotheses some_) (named : Inside some_ type) : Proposition world (hypotheses.only some_) type := match h with
  | .is a b c => have a' := a.alone bare closed named; .is a'.1 (b.alone bare closed a'.2 (Inside.bare rfl)) c
end
/-- What a term reaches holds with a variable those its type names. -/
theorem Reached.closed {term : Term} : Closed hypotheses (Reached hypotheses term) := fun _ _ among there _ at_ => .typed among there at_
theorem Term.Within.here {term : Term} : term.Within hypotheses term := fun _ at_ => .named at_
theorem Term.Within.then {one next other : Term} (first : one.Within hypotheses next) (last : next.Within hypotheses other) : one.Within hypotheses other := fun id at_ => ((first id at_).stays Reached.closed last).1
theorem Term.Within.bare {one other : Term} (is : one.frees = []) : one.Within hypotheses other := Inside.bare is
/-- What a part reaches the whole reaches. -/
theorem Term.Within.of_part {one part term : Term} (h : one.Within hypotheses part) (is : part.frees ⊆ term.frees) : one.Within hypotheses term := h.then fun _ at_ => .named (is at_)
/-- A term's type names no variable the term does not reach. -/
theorem Typed.within (bare : world.Bare) {term type : Term} (h : Typed world hypotheses term type) : type.Within hypotheses term := (h.alone bare Reached.closed Term.Within.here).2
rests_on Typed.within
/-- No variable supposed. -/
def Hypotheses.none : Hypotheses := fun _ => Option.none
theorem Hypotheses.only_none {hypotheses : Hypotheses} : hypotheses.only (fun _ => False) = .none := by funext id; simp [Hypotheses.only, Hypotheses.none]
/-- What is judged of terms without free variables needs no variable supposed. -/
theorem Typed.unsupposed (bare : world.Bare) {hypotheses : Hypotheses} {term type : Term} (h : Typed world hypotheses term type) (is : term.frees = []) : Typed world .none term type ∧ type.frees = [] := by
  have ⟨typed, named⟩ := h.alone bare (some_ := fun _ => False) (fun _ _ no => no.elim) (Inside.bare is)
  exact ⟨Hypotheses.only_none ▸ typed, List.eq_nil_iff_forall_not_mem.mpr fun id at_ => named id at_⟩
rests_on Typed.unsupposed
theorem Equal.unsupposed (bare : world.Bare) {hypotheses : Hypotheses} {one other : Term} (h : Equal world hypotheses one other) (left : one.frees = []) (right : other.frees = []) : Equal world .none one other :=
  Hypotheses.only_none ▸ h.alone bare (some_ := fun _ => False) (fun _ _ no => no.elim) (Inside.bare left) (Inside.bare right)
rests_on Equal.unsupposed
theorem Becomes.unsupposed (bare : world.Bare) {hypotheses : Hypotheses} {one other : Term} (h : Becomes world hypotheses one other) (left : one.frees = []) (right : other.frees = []) : Becomes world .none one other :=
  Hypotheses.only_none ▸ h.alone bare (some_ := fun _ => False) (fun _ _ no => no.elim) (Inside.bare left) (Inside.bare right)
end Language.Kernel
