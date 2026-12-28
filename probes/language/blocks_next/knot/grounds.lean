/- What the types of the functions that make statements mean over an environment: its own record, a checker beside it, terms, levels and what is said of counts. -/
import laid_beside
import typing
import bound_locals
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

abbrev tTerm : Ty := .atom "Term"
abbrev tInts : Ty := .record "Integers" [("type", tTerm), ("natural", tTerm), ("negative", tTerm), ("sum", tTerm), ("minus", tTerm), ("not_above", tTerm)]
/-- What a part of an atom is. -/
inductive PartOf : String → String → Ty → Prop
  | shape : PartOf "Term" "shape" (.atom "Shape")
  | loose : PartOf "Term" "loose" .int
  | hash : PartOf "Term" "hash" .int
  | free : PartOf "Term" "holds_free" .truth
  | open_ : PartOf "Term" "holds_parameter" .truth
  | binder : PartOf "Local" "binder" .text
  | domain : PartOf "Local" "domain" tTerm
  | variable_ : PartOf "Local" "variable" tTerm
  | literals : PartOf "Environment" "literals" (.optional (.atom "Literals"))
  | numbers : PartOf "Environment" "numbers" (.optional (.atom "Numbers"))
  | integers : PartOf "Environment" "integers" (.optional tInts)
  | given : PartOf "Environment" "given" (.function [.text, tTerm] .truth)
  | core : PartOf "Environment" "core" (.atom "map")
  | environment : PartOf "Checker" "environment" (.atom "Environment")
  | levels : PartOf "Checker" "levels" (.list .text)
  | literal {field : String} : field ∈ ["number", "text", "truth", "yes_case", "no_case"] → PartOf "Literals" field tTerm
  | number {field : String} : field ∈ ["number", "zero", "successor", "truth", "yes_case", "no_case", "equality"] → PartOf "Numbers" field tTerm
/-- What the cases a function makes hold. -/
inductive BuildsOf : String → List Ty → String → Prop
  | parameter : BuildsOf (case% "Parameter") [.text] "Level"
  | zero : BuildsOf (case% "Zero") [] "Level"
  | successor : BuildsOf (case% "Successor") [.atom "Level"] "Level"
  | defined : BuildsOf (case% "Defined") [tTerm] "DeclarationKind"
  | theorem_ : BuildsOf (case% "Theorem") [tTerm] "DeclarationKind"
  | shortcut (shortcut : Shortcut) : BuildsOf shortcut.named [] "Shortcut"
/-- What the cases a pattern asks for hold. -/
inductive SplitsOf : String → String → List Ty → Prop
  | constant : SplitsOf "Shape" (case% "Constant") [.text, .list (.atom "Level"), .int]
  | pi : SplitsOf "Shape" (case% "Pi") [.text, tTerm, tTerm]
  | lambda : SplitsOf "Shape" (case% "Lambda") [.text, tTerm, tTerm]
  | letIn : SplitsOf "Shape" (case% "LetIn") [.text, tTerm, tTerm, tTerm]
  | apply : SplitsOf "Shape" (case% "Apply") [tTerm, tTerm]
  | free : SplitsOf "Shape" (case% "Free") [.int]
  | projection : SplitsOf "Shape" (case% "Projection") [.atom "Owner", .int, tTerm]
  | shortcut (shortcut : Shortcut) : SplitsOf "Shortcut" shortcut.named []
/-- All cases of the shortcuts. -/
inductive WordsOf : String → List String → Prop
  | shortcuts : WordsOf "Shortcut" ([.add, .subtract, .multiply, .power, .equal, .atMost, .divide, .remainder, .difference].map Shortcut.named)
/-- The words of the types, where these functions are typed and these constants kept. -/
def lexicon (signed : String → Signature → Prop) (kept : List (String × Ty)) : Lexicon := ⟨signed, kept, PartOf, BuildsOf, SplitsOf, WordsOf⟩

/-- How a world came of another: each step as the rules allow. -/
inductive World.Became : World → World → Prop
  | same {world : World} : world.Became world
  | declares {first world : World} {id : Int} {declared : Declared} {law : Bool} {offered : Option Term} : first.Became world → world.Free id declared → Licensed world .none declared.type law offered → (world.with id declared).Settled → first.Became (world.with id declared)
  | block {first world larger : World} {r : Roll} {names : List String} {written : WrittenBlock} {before after : State} : first.Became world → BlockLetIn world r names written before after → world.Within larger → larger.Settled → first.Became larger
theorem World.Became.then {one two three : World} (first : one.Became two) (next : two.Became three) : one.Became three := by
  induction next with
  | same => exact first
  | declares _ free licensed settled ih => exact .declares ih free licensed settled
  | block _ goes within settled ih => exact .block ih goes within settled

/-- A world and where its environment stands. -/
structure Setting where
  world : World
  r : Roll
  /-- no promise waits for its declaration -/
  calm : r.waits = false
/-- The same environment in another world. -/
def Setting.on (s : Setting) (world : World) : Setting := ⟨world, s.r, s.calm⟩
/-- One goes on in the other. -/
structure Setting.Grows (one two : Setting) : Prop where
  roll : ∃ counts beside, two.r = { one.r with counts, beside }
  lists : ∀ place items, (place, .list items) ∈ one.r.beside → ∃ items', (place, .list items') ∈ two.r.beside
  counts : ∀ {seen seen' : List Object} {value : Value} {counting : Counting}, Sees seen seen' → Numbers one.world counting one.r.counts seen value → ∃ counting', Numbers two.world counting' two.r.counts seen' value
  became : one.world.Became two.world
/-- What each atom is. -/
inductive AtomOf (s : Setting) (objects : List Object) : String → Value → Prop
  | term {term : Term} {value : Value} : Held objects term value → AtomOf s objects "Term" value
  | owner {id : Int} {value : Value} : Named objects id value → AtomOf s objects "Owner" value
  | level (level : Level) : AtomOf s objects "Level" level.held
  | shape {term : Term} {value : Value} : Shaped objects term value → AtomOf s objects "Shape" value
  | kind {term : Term} {value : Value} {word : String} : word ∈ [case% "Defined", case% "Theorem"] → Held objects term value → AtomOf s objects "DeclarationKind" (.case word [value])
  | shortcut (shortcut : Shortcut) : AtomOf s objects "Shortcut" (.case shortcut.named [])
  | local_ {one : Int × Term} {value : Value} : Binding objects one value → AtomOf s objects "Local" value
  | environment : AtomOf s objects "Environment" (.object s.r.record)
  | core : AtomOf s objects "map" (.object s.r.core.1)
  | checker {address list : Nat} {fields : List (String × Value)} {names : List String} {levels : Value} {items : List Value} : objects[address]? = some (.record "Checker" fields) → fields.lookup "environment" = some (.object s.r.record) → fields.lookup "levels" = some levels → Items objects (names.map .text) levels →
      fields.lookup "hypotheses" = some (.object list) → (list, .list items) ∈ s.r.beside → AtomOf s objects "Checker" (.object address)
  | literals {address : Nat} {a b c d e : Value} : objects[address]? = some (.record "Literals" [("number", a), ("text", b), ("truth", c), ("yes_case", d), ("no_case", e)]) → (∀ value ∈ [a, b, c, d, e], ∃ term, Held objects term value) → AtomOf s objects "Literals" (.object address)
  | numbers {counting : Counting} {value : Value} : Numbers s.world counting s.r.counts objects value → AtomOf s objects "Numbers" value
theorem AtomOf.later {one two : Setting} {name : String} {objects others : List Object} {value : Value} (grows : one.Grows two) (sees : Sees objects others) (h : AtomOf one objects name value) : AtomOf two others name value := by
  obtain ⟨counts, beside, same⟩ := grows.roll
  cases h with
  | term held => exact .term (held.seen sees)
  | owner named => exact .owner (named.seen sees)
  | level level => exact .level level
  | shape shaped => exact .shape (Shaped.seen sees shaped)
  | kind among held => exact .kind among (held.seen sees)
  | shortcut one => exact .shortcut one
  | local_ is => exact .local_ (is.seen sees)
  | environment => rw [show one.r.record = two.r.record by rw [same]]; exact .environment
  | core => rw [show one.r.core.1 = two.r.core.1 by rw [same]]; exact .core
  | checker there environment levels names hypotheses among =>
    obtain ⟨items', among'⟩ := grows.lists _ _ among
    obtain ⟨list, is, listed⟩ := names
    exact .checker (sees there (by nofun)) (by rw [environment, same]) levels ⟨list, is, sees listed (by nofun)⟩ hypotheses among'
  | literals there each => exact .literals (sees there (by nofun)) fun value among => (each value among).imp fun _ held => held.seen sees
  | numbers is => obtain ⟨_, is'⟩ := grows.counts sees is; exact .numbers is'
theorem Setting.Grows.same {one : Setting} : one.Grows one := ⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun sees is => ⟨_, is.seen sees fun _ shows => shows.before sees⟩, .same⟩
theorem Setting.Grows.then {one two three : Setting} (first : one.Grows two) (next : two.Grows three) : one.Grows three :=
  ⟨by obtain ⟨_, _, a⟩ := first.roll; obtain ⟨_, _, b⟩ := next.roll; exact ⟨_, _, by rw [b, a]⟩, fun place items is => let ⟨items', is⟩ := first.lists place items is; next.lists place items' is,
    fun sees is => let ⟨_, is⟩ := first.counts sees is; next.counts (fun there _ => there) is, first.became.then next.became⟩

/-! ### A state good for a world -/

variable {s two : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object}
/-- The environment stands, with these lists beside it. -/
def Setting.Good (s : Setting) (beside : List (Nat × Object)) (globals : List (String × Value)) (objects : List Object) : Prop :=
  Upright s.world (s.r.with (beside ++ s.r.beside)) ⟨[], globals, objects, {}⟩
def Setting.own (s : Setting) (beside : List (Nat × Object)) (address : Nat) : Bool := s.r.own address || beside.any (·.1 == address)
/-- An atom of a name is what that name's atoms are. -/
syntax "atom_is " str : tactic
macro_rules | `(tactic| atom_is $word) => `(tactic| (intro atom; generalize is : ($word : String) = name at atom; cases atom <;> first | (exact absurd is (by decide)) | skip))
theorem AtomOf.term_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Term" value → ∃ term, Held objects term value := by atom_is "Term"; rename_i held; exact ⟨_, held⟩
theorem AtomOf.owner_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Owner" value → ∃ id, Named objects id value := by atom_is "Owner"; rename_i named; exact ⟨_, named⟩
theorem AtomOf.level_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Level" value → ∃ level : Level, value = level.held := by atom_is "Level"; exact ⟨_, rfl⟩
theorem AtomOf.shape_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Shape" value → ∃ term, Shaped objects term value := by atom_is "Shape"; rename_i shaped; exact ⟨_, shaped⟩
theorem AtomOf.shortcut_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Shortcut" value → ∃ shortcut : Shortcut, value = .case shortcut.named [] := by atom_is "Shortcut"; exact ⟨_, rfl⟩
theorem AtomOf.local_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Local" value → ∃ one, Binding objects one value := by atom_is "Local"; rename_i binds; exact ⟨_, binds⟩
theorem AtomOf.environment_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Environment" value → value = .object s.r.record := by atom_is "Environment"; rfl
theorem AtomOf.core_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "map" value → value = .object s.r.core.1 := by atom_is "map"; rfl
theorem AtomOf.kind_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "DeclarationKind" value → ∃ (term : Term) (held : Value) (word : String), value = .case word [held] ∧ word ∈ [case% "Defined", case% "Theorem"] ∧ Held objects term held := by
  atom_is "DeclarationKind"; rename_i among held _; exact ⟨_, _, _, rfl, among, held⟩
theorem AtomOf.checker_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Checker" value → ∃ (address list : Nat) (fields : List (String × Value)) (names : List String) (levels : Value) (items : List Value), value = .object address ∧ objects[address]? = some (.record "Checker" fields) ∧
    fields.lookup "environment" = some (.object s.r.record) ∧ fields.lookup "levels" = some levels ∧ Items objects (names.map .text) levels ∧ fields.lookup "hypotheses" = some (.object list) ∧ (list, .list items) ∈ s.r.beside := by
  atom_is "Checker"; rename_i there environment levels names hypotheses among _; exact ⟨_, _, _, _, _, _, rfl, there, environment, levels, names, hypotheses, among⟩
theorem AtomOf.literals_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Literals" value → ∃ address a b c d e, value = .object address ∧ objects[address]? = some (.record "Literals" [("number", a), ("text", b), ("truth", c), ("yes_case", d), ("no_case", e)]) ∧ ∀ value ∈ [a, b, c, d, e], ∃ term, Held objects term value := by
  atom_is "Literals"; rename_i there each _; exact ⟨_, _, _, _, _, _, rfl, there, each⟩
theorem AtomOf.numbers_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Numbers" value → ∃ counting, Numbers s.world counting s.r.counts objects value := by atom_is "Numbers"; rename_i says; exact ⟨_, says⟩
theorem Setting.own_is (address : Nat) : s.own beside address = (s.r.with (beside ++ s.r.beside)).own address := by
  rw [Bool.eq_iff_iff, Roll.with_own, Setting.own, Bool.or_eq_true, ← show (s.r.with s.r.beside) = s.r from rfl, Roll.with_own]
  simp only [List.any_eq_true, beq_iff_eq, List.map_append, List.mem_append, List.mem_map]
  constructor
  · rintro ((a | b) | c)
    · exact .inl a
    · exact .inr (.inr b)
    · exact .inr (.inl c)
  · rintro (a | c | b)
    · exact .inl (.inl a)
    · exact .inr c
    · exact .inl (.inr b)
theorem Setting.seen_is : hide (s.own beside) objects = (s.r.with (beside ++ s.r.beside)).seen objects := congrArg (hide · objects) (funext own_is)
theorem Listing.perm {one other : List (Nat × Object)} (h : Listing one objects) (same : List.Perm one other) : Listing other objects :=
  ⟨(same.map _).nodup_iff.mp h.1, fun one among => h.2 one (same.mem_iff.mpr among)⟩
theorem Setting.Good.listing (h : s.Good beside globals objects) : Listing (beside ++ s.r.beside) objects := h.enrolled.facts .beside
theorem Setting.Good.apart (h : s.Good beside globals objects) : ∀ one ∈ beside ++ s.r.beside, ∀ p, p ≠ .beside → one.1 ∉ s.r.places p := fun one among p other is =>
  other (h.enrolled.single p .beside one.1 (Roll.with_places other _ ▸ is) (List.mem_map_of_mem among))
theorem Setting.Good.inside (h : s.Good beside globals objects) {address : Nat} (own : s.own beside address = true) : address < objects.length := by
  rw [Setting.own_is] at own; obtain ⟨p, among⟩ := Roll.own_is.mp own; exact h.enrolled.inside p address among
/-- With other things beside it all stands, where what was shown is. -/
theorem Setting.Good.laid {beside' : List (Nat × Object)} {objects' : List Object} (h : s.Good beside globals objects) (sees : Sees (hide (s.own beside) objects) (hide (s.own beside') objects'))
    (same : ∀ p, p ≠ .beside → ∀ address ∈ s.r.places p, objects'[address]? = objects[address]?) (listing : Listing (beside' ++ s.r.beside) objects') (apart : ∀ one ∈ beside' ++ s.r.beside, ∀ p, p ≠ .beside → one.1 ∉ s.r.places p) : s.Good beside' globals objects' := by
  rw [Setting.seen_is, Setting.seen_is] at sees
  exact Upright.laid (r := s.r.with (beside ++ s.r.beside)) h sees (fun p other address among => same p other address (Roll.with_places other _ ▸ among)) listing (fun one among p other => Roll.with_places other _ ▸ apart one among p other)
theorem Setting.Good.more (more : List Object) (h : s.Good beside globals objects) : s.Good beside globals (objects ++ more) := by
  refine h.laid ?_ (fun p other address among => List.getElem?_append_left (h.enrolled.inside p address (Roll.with_places other _ ▸ among))) ⟨h.listing.1, fun one among => ⟨kept _ (h.listing.2 one among).1, (h.listing.2 one among).2⟩⟩ h.apart
  rw [hide_more fun address own => h.inside own]; exact Sees.more _
theorem Setting.own_perm {others : List (Nat × Object)} (same : List.Perm beside others) : s.own beside = s.own others := by
  funext address; simp only [Setting.own]; congr 1; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]; exact ⟨fun ⟨one, a, b⟩ => ⟨one, same.mem_iff.mp a, b⟩, fun ⟨one, a, b⟩ => ⟨one, same.mem_iff.mpr a, b⟩⟩
theorem Setting.Good.perm {others : List (Nat × Object)} (h : s.Good beside globals objects) (same : List.Perm beside others) : s.Good others globals objects :=
  h.laid (by rw [Setting.own_perm same]; exact fun there _ => there) (fun _ _ _ _ => rfl) (h.listing.perm (same.append_right _)) fun one among => h.apart one ((same.append_right _).mem_iff.mpr among)
theorem Setting.Good.opened (object : Object) (shown : object ≠ .hidden) (h : s.Good beside globals objects) : s.Good ((objects.length, object) :: beside) globals (objects ++ [object]) := by
  have low : ∀ one ∈ beside ++ s.r.beside, one.1 < objects.length := fun one among => (List.getElem?_eq_some_iff.mp (h.listing.2 one among).1).1
  refine h.laid (hidden_sees (fun address own there => ?_) (Sees.more _)) (fun p other address among => List.getElem?_append_left (h.enrolled.inside p address (Roll.with_places other _ ▸ among))) ⟨?_, fun one among => ?_⟩ fun one among p other is => ?_
  · simp only [Setting.own, List.any_cons, Bool.or_eq_true, beq_iff_eq] at own ⊢
    rcases own with a | rfl | b
    · exact .inl a
    · simp at there
    · exact .inr b
  · refine List.nodup_cons.mpr ⟨fun is => ?_, h.listing.1⟩
    obtain ⟨one, among, is⟩ := List.mem_map.mp is
    exact absurd (low one among) (by simp at is; omega)
  · rcases List.mem_cons.mp among with rfl | among
    · exact ⟨by simp, shown⟩
    · exact ⟨kept _ (h.listing.2 one among).1, (h.listing.2 one among).2⟩
  · rcases List.mem_cons.mp among with rfl | among
    · exact absurd (h.enrolled.inside p objects.length (by rw [Roll.with_places other]; exact is)) (by simp)
    · exact h.apart one among p other is
theorem Setting.Good.changed {address : Nat} {object : Object} (object' : Object) (shown : object' ≠ .hidden) (h : s.Good ((address, object) :: beside) globals objects) : s.Good ((address, object') :: beside) globals (objects.set address object') := by
  have low := (List.getElem?_eq_some_iff.mp (h.listing.2 _ (.head _)).1).1
  have fresh := (List.nodup_cons.mp h.listing.1).1
  have owned : s.own ((address, object) :: beside) = s.own ((address, object') :: beside) := by funext other; simp [Setting.own]
  refine h.laid ?_ (fun p other place among => List.getElem?_set_ne fun is => h.apart (address, object) (.head _) p other (by show address ∈ _; rw [is]; exact among)) ⟨h.listing.1, fun one among => ?_⟩ fun one among => ?_
  · rw [owned, show hide (s.own ((address, object') :: beside)) (objects.set address object') = hide (s.own ((address, object') :: beside)) objects from congrArg State.objects (State.hiding_set (state := State.mk [] [] objects {}) (by simp [Setting.own]))]
    exact fun there _ => there
  · rcases List.mem_cons.mp among with rfl | among
    · exact ⟨List.getElem?_set_self low, shown⟩
    · exact ⟨by rw [List.getElem?_set_ne fun is => fresh (List.mem_map.mpr ⟨one, among, is.symm⟩)]; exact (h.listing.2 one (.tail _ among)).1, (h.listing.2 one (.tail _ among)).2⟩
  · rcases List.mem_cons.mp among with rfl | among
    · exact h.apart (address, object) (.head _)
    · exact h.apart one (.tail _ among)
theorem Setting.Good.fewer {between : List (Nat × Object)} (h : s.Good (between ++ beside) globals objects) : s.Good beside globals objects := by
  have within : ∀ one ∈ beside ++ s.r.beside, one ∈ (between ++ beside) ++ s.r.beside := fun one among => by simp only [List.mem_append] at among ⊢; exact among.elim (.inl ∘ .inr) .inr
  refine h.laid (hidden_sees (fun address own _ => ?_) fun there _ => there) (fun _ _ _ _ => rfl) ⟨?_, fun one among => h.listing.2 one (within one among)⟩ fun one among => h.apart one (within one among)
  · simp only [Setting.own, List.any_append, Bool.or_eq_true] at own ⊢; exact own.elim .inl fun is => .inr (.inr is)
  · have := h.listing.1; rw [List.append_assoc, List.map_append] at this; exact (List.nodup_append.mp this).2.1
/-- The constants an environment asks for. -/
def ground_keys : List String := [shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?", shared% "ZERO" ∈ "divided (Magnitude, Magnitude) -> Division", shared% "ONE () -> Magnitude" ∈ "ONE () -> Magnitude", shared% "LARGEST_MAGNITUDE () -> Magnitude" ∈ "LARGEST_MAGNITUDE () -> Magnitude",
  shared% "POWER_LARGEST () -> Magnitude" ∈ "POWER_LARGEST () -> Magnitude", shared% "PROP () -> Term" ∈ "PROP () -> Term", shared% "TYPE_LEVEL () -> Level" ∈ "TYPE_LEVEL () -> Level", shared% "QUOTIENT_LEVELS () -> list<text>" ∈ "QUOTIENT_LEVELS () -> list<text>"]
theorem Setting.Good.shares {key : String} {value : Value} (apart : ∀ other ∈ ground_keys, other ≠ key) (h : s.Good beside globals objects) : s.Good beside (replaced key value globals) objects := by
  have same : ∀ other ∈ ground_keys, (replaced key value globals).lookup other = globals.lookup other := fun other among => by rw [lookup_replaced]; exact ite_eq_right (apart other among)
  obtain ⟨settled, counted, enrolled, ⟨rows, constants⟩, levels⟩ := h
  refine ⟨settled, counted, enrolled, ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact rows
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.none
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.one
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.largest
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.power
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.prop
  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.level
  · unfold LevelsKept; dsimp only; rw [same _ (by simp [ground_keys])]; exact levels
end Language.Kernel
