/- The heap of a program that is run: its big ints are the runtime's, which is wax of the same module and keeps them in its own half of the store.
   What the slow words are said to do for the rows of ints, their own code does. -/
import layout
import sound
import carried
import told_digits
import forms_apart
namespace Language.Wasm
open _root_.Wasm Language.Words Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
namespace Layout
variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory}

/-- One half in words alone: a word stands for the small int it is. -/
def words (ready : Memory → Prop) (spared : ∀ {s s'}, ready s → layout.Spares mine s s' → ready s') : layout.Numbers mine other functions first where
  ready := ready
  holds _ word n := Small n ∧ word.toBitVec.toInt = n
  «small» _ is := ⟨And.right, fun same => ⟨same ▸ is, same⟩⟩
  range _ holds := by have := holds.1.1; omega
  one_word _ one two := by
    rw [← one.2, ← two.2, BitVec.toInt_inj, UInt64.toBitVec_inj]
  spared still _ spares _ := ⟨spared still spares, fun _ _ holds => holds⟩
  lasting _ _ _ holds := holds
/-- The runtime, and the runtime from a store on: its run leaves the other half as it was there. -/
def runtime : layout.Numbers other mine functions first.turned := words (fun _ => True) fun _ _ => trivial
def runtime_from (start : Memory) : layout.Numbers other mine functions first.turned := words (layout.Spares other start) Spares.trans

/-- What a machine is said to keep of ints past a word: fewer than 2^29, each small enough for the runtime's own work on it. -/
structure Allowed (kept : List Int) : Prop where
  few : kept.length < 2 ^ 29
  fits : ∀ n ∈ kept, Kernel.Runtime.Fits (n.natAbs * 1000000000 * 1000000000)

/-- The runtime's store stands for forms in which it keeps these big ints. -/
def Counts (layout : Layout) (mine other : layout.Side) (functions : Array funcinst) (first : Memory) (kept : List Int) (s : Memory) : Prop :=
  ∃ state : State, (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).ready s.turned ∧
    Held (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) state.objects state.globals state.world s.turned ∧
    Kernel.Runtime.Numbering state s.ints ∧ ∀ n ∈ s.ints, n ∈ kept
theorem Counts.few {kept : List Int} (allowed : Allowed kept) (h : Counts layout mine other functions first kept s) : s.ints.length < 2 ^ 29 := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, keeping, _⟩, inside⟩ := h
  exact Nat.lt_of_le_of_lt (keeping.once.length_le_of_subset inside) allowed.few
theorem Counts.past {kept : List Int} (h : Counts layout mine other functions first kept s) {place : Nat} (there : s.ints[place]? = some n) : inWord n = false := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, keeping, _⟩, _⟩ := h
  obtain ⟨_, _, past, _⟩ := keeping.each _ _ there; exact past

theorem in_word : inWord n = true ↔ Small n := by simp [inWord, Small]

/-- The numbers of the program that is run: a small int is its own word, a big one's word is its place among those kept, from 2^62 on. -/
def machine (kept : List Int) (apart : ∀ address, mine.has address → ¬ other.has address) : layout.Numbers mine other functions first where
  ready := Counts layout mine other functions first kept
  holds s word n := (Small n ∧ word.toBitVec.toInt = n) ∨ ∃ place : Nat, word.toBitVec.toInt = 4611686018427387904 + place ∧ s.ints[place]? = some n
  «small» _ is := ⟨fun h => h.elim And.right fun ⟨place, at_, _⟩ => by have := is.2; omega, fun same => .inl ⟨same ▸ is, same⟩⟩
  range _ holds := by
    rcases holds with ⟨⟨h, _⟩, same⟩ | ⟨place, at_, _⟩ <;> omega
  one_word {s one two a b} ready h g := by
    have words : one = two ↔ one.toBitVec.toInt = two.toBitVec.toInt := by rw [BitVec.toInt_inj, UInt64.toBitVec_inj]
    rw [words]
    rcases h with ⟨h, same⟩ | ⟨place, same, there⟩ <;> rcases g with ⟨g, same'⟩ | ⟨place', same', there'⟩
    · rw [same, same']
    · have past := ready.past there'
      constructor
      · intro is; have := h.2; omega
      · rintro rfl; rw [in_word.mpr h] at past; cases past
    · have past := ready.past there
      constructor
      · intro is; have := g.2; omega
      · rintro rfl; rw [in_word.mpr g] at past; cases past
    · constructor
      · intro is
        have : place = place' := by omega
        subst this; exact Option.some.inj (there.symm.trans there')
      · rintro rfl
        obtain ⟨_, _, _, ⟨_, _, _, _, _, keeping, _⟩, _⟩ := ready
        have := (keeping.once.getElem?_inj (List.getElem?_eq_some_iff.mp there).1).mp (there.trans there'.symm)
        omega
  spared {s s'} counts order spares shared := by
    obtain ⟨state, ready, held, numbering, inside⟩ := counts
    have globals : ∀ address, other.has address → s'.GLOBALS[address]? = s.GLOBALS[address]? := fun address own => spares.globals address fun is => apart address is own
    have ready' : (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).ready s'.turned :=
      ⟨order.turned, ready.2.1.later (s := s.turned) (s' := s'.turned) globals (fun _ _ holds => holds) (fun v t is => (spares.texts v t is.turned).turned), trivial⟩
    obtain ⟨world, now⟩ := shared _ (held.outside.as rfl rfl)
    refine ⟨⟨{ state with world }, ready', held.calm (calm_turned apart spares ready' fun _ _ holds => holds) (now.as rfl rfl), spares.ints ▸ numbering.grown (List.prefix_refl _) rfl, spares.ints ▸ inside⟩, fun word n holds => ?_⟩
    rw [spares.ints]; exact holds
  lasting since _ _ holds := holds.imp id fun ⟨place, at_, there⟩ => ⟨place, at_, by
    obtain ⟨more, same⟩ := since.ints
    rw [← same]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩

section
variable {m : moduleinst} {signatures : Module} {kept : List Int} {apart : ∀ address, mine.has address → ¬ other.has address} {s : Memory}

/-- A word of the program is a word of the runtime's forms. -/
theorem word_read {numbers : layout.Numbers other mine functions first.turned} (is : ∀ word n, Small n ∧ word.toBitVec.toInt = n → numbers.holds s.turned word n)
    (holds : (machine (layout := layout) (functions := functions) (first := first) kept apart).holds s word n) : ∃ value, Kernel.Runtime.Stands s.ints n value ∧ Stands (layout.heap numbers) s.turned .int value [int64 word] := by
  rcases holds with ⟨low, same⟩ | ⟨place, at_, there⟩
  · exact ⟨_, .inl ⟨in_word.mpr low, rfl⟩, .int (by exact is _ _ ⟨low, same⟩)⟩
  · exact ⟨_, .inr ⟨place, rfl, there⟩, .bare at_ fun low => by have := low.2; omega⟩

/-- Where a body of the runtime's, run on the program's store, comes to what its forms do: the program's own things stay as they are, and of the big
    ints it keeps there are at most those the forms made more. -/
theorem runtime_returned {gives : Ty} {inner : State} {body : Form} {good : List Int → Value → Prop} (sees : layout.outside s inner.world) (ready : (layout.heap (machine (functions := functions) (first := first) kept apart)).ready s)
    (does : ∃ last out value more, Ends Kernel.inWords inner body last out ∧ called out = .value value ∧ Kernel.Runtime.Numbering last (s.ints ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ good (s.ints ++ more) value)
    (returned : Returned Kernel.inWords (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) s.turned)) gives inner body s.turned own under rest d after outcome) :
    ∃ (s' : Memory) (vs : List val) (value : Value), (layout.heap (machine (functions := functions) (first := first) kept apart)).Quiet s s' ∧ good s'.ints value ∧
      Stands (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) s'.turned gives value vs ∧ Within d (s', own) (under ++ pushed vs) rest after outcome := by
  obtain ⟨order, keeps, _, _, _, _, inside⟩ := ready
  obtain ⟨last, out, value, more, ends, is_value, numbering', new, right⟩ := does
  obtain ⟨state', t, ending, ends', said⟩ := returned
  obtain ⟨same, same_out⟩ := ends_once ends ends'
  subst same; subst same_out
  rcases said with said | ⟨later, held', ⟨value', vs, is, stands, h⟩ | ⟨_, fell⟩⟩
  · rw [is_value] at said; cases said
  · cases is_value.symm.trans is
    obtain ⟨torder, tkept, spares⟩ := later.1
    let t' : Memory := { t with ints := s.ints ++ more }
    have order' : layout.InOrder other mine functions first.turned t' :=
      { torder with since := { torder.since with ints := order.since.ints.trans (List.prefix_append ..) } }
    have ready'' : (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).ready t' :=
      ⟨order', tkept.later (fun _ _ => rfl) (fun _ _ holds => holds) fun _ _ is => is, trivial⟩
    have quiet : (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).Quiet t t' :=
      ⟨⟨⟨ready'', fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ is => is.as rfl rfl⟩
    have numbers : ∀ word n, (machine (layout := layout) (functions := functions) (first := first) kept apart).holds s word n → (machine (layout := layout) (functions := functions) (first := first) kept apart).holds t'.turned word n :=
      fun word n holds => holds.imp id fun ⟨place, at_, there⟩ => ⟨place, at_, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩
    have texts : ∀ v x, layout.spells s v x → layout.spells t'.turned v x := fun v x is => (spares.texts v x is.turned).turned
    have globals' : ∀ address, mine.has address → t'.turned.GLOBALS[address]? = s.GLOBALS[address]? := fun address own => spares.globals address (apart address own)
    have all : ∀ n ∈ s.ints ++ more, n ∈ kept := fun n member => by
      rcases List.mem_append.mp member with old | added
      · exact inside n old
      · obtain ⟨_, _, _, _, _, keeping, _⟩ := numbering'
        obtain ⟨place, there⟩ := List.getElem?_of_mem member
        obtain ⟨_, _, past, _⟩ := keeping.each _ _ there
        exact (new n added).resolve_left (by rw [past]; simp)
    have seen : last.world = inner.world := ends_apart rfl ends
    refine ⟨t'.turned, vs, _, ⟨⟨⟨⟨order'.turned, keeps.later globals' numbers texts, last, ready'', (held_alike (one := runtime_from s.turned) (two := runtime) rfl held').quiet quiet, numbering', all⟩, numbers, texts,
      fun address kept there ⟨place, is, typed⟩ => spares.frozen address kept there (frozen_kept (mine.known _ is) typed), fun place entry there => (congrArg (·[place]?) spares.others).trans there⟩,
      spares.others, spares.otherArrays, spares.objects, spares.items, fun entry member address there => globals' address (.inr ⟨entry, member, there⟩)⟩, fun world is => by
        have same := Outside.one sees (is.as rfl rfl)
        have now := held'.outside
        rw [seen, ← same] at now
        exact now.as rfl rfl⟩, right, (stands_alike (one := runtime_from s.turned) (two := runtime) rfl stands).later quiet.later, h⟩
  · exact absurd (is_value) (fell.no_value _)
/-- A call of one of the runtime's functions with what stands for its forms' values comes to what its forms do with them; the program's own things stay as
    they are, and of the big ints it keeps there are at most those the forms made more. -/
theorem runtime_called {address : funcaddr} {signature : Signature} {values : List Value} {vs : List val} (allowed : Allowed kept) (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    (known : signature ∈ signatures.functions key) (at_address : m.FUNCS[signature.place.toNat]? = some address) {good : List Int → Value → Prop}
    (does : ∀ {state}, Kernel.Runtime.Numbering state s.ints → s.ints.length < 2 ^ 29 →
      Calls Kernel.inWords key values state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Runtime.Numbering after (s.ints ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ good (s.ints ++ more) value)
    (short : d ≤ 2 ^ 62) (ready : (layout.heap (machine (functions := functions) (first := first) kept apart)).ready s)
    (stand : StandAll (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) s.turned)) s.turned signature.takes values vs)
    (h : Within d (s, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome) :
    ∃ (s' : Memory) (vs : List val) (value : Value), (layout.heap (machine (functions := functions) (first := first) kept apart)).Quiet s s' ∧ good s'.ints value ∧
      Stands (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) s'.turned signature.gives value vs ∧ Within d (s', own) (under ++ pushed vs) rest after outcome := by
  have few := Counts.few allowed ready.2.2
  obtain ⟨_, _, state, ready', held, numbering, _⟩ := id ready
  obtain ⟨function, last, out, defined, fits, ends, _, value, more, is_value, numbering', new, right⟩ := (does numbering few).ends
  obtain ⟨body, _, defined', ⟨_, _, rfl⟩, returned⟩ := (calls_meet (carries s.turned) d short).1 (called := .named key) (state := state) (s := s.turned) known at_address
    ⟨ready'.1, ready'.2.1, Spares.same⟩ (held_alike (one := runtime) (two := runtime_from s.turned) rfl held) stand h
  cases defined.symm.trans defined'
  refine runtime_returned ?_ ready ⟨last, out, value, more, ends, is_value, numbering'.grown ⟨[], by simp⟩ rfl, new, right⟩ returned
  exact held.outside.as rfl rfl
/-- An int the machine is said to have leaves the runtime room for its work on it. -/
theorem Allowed.room (allowed : Allowed kept) (is : inWord n = true ∨ n ∈ kept) : Kernel.Runtime.Fits (n.natAbs * 1000000000 * 1000000000) := by
  rcases is with low | member
  · intro k less
    rcases Nat.lt_or_ge k 268435456 with few | many
    · exact few
    · have := Nat.pow_le_pow_right (n := 1000000000) (by decide) (show 5 ≤ k by omega)
      have := (in_word.mp low).1; have := (in_word.mp low).2
      omega
  · exact allowed.fits n member
theorem machine_has (ready : (layout.heap (machine (functions := functions) (first := first) kept apart)).ready s) (holds : (machine (layout := layout) (functions := functions) (first := first) kept apart).holds s word n) : inWord n = true ∨ n ∈ kept := by
  obtain ⟨_, _, _, _, _, _, inside⟩ := ready
  exact holds.imp (fun h => in_word.mpr h.1) fun ⟨_, _, there⟩ => inside n (List.mem_of_getElem? there)
/-- The runtime's word for a value is the program's. -/
theorem word_answered (is : Kernel.Runtime.Stands s.ints n value) (stands : Stands (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) s.turned .int value vs) :
    ∃ v, vs = [v] ∧ (layout.heap (machine (functions := functions) (first := first) kept apart)).whole n s v := by
  rcases is with ⟨low, rfl⟩ | ⟨place, rfl, there⟩
  · cases stands with | int holds => exact ⟨_, rfl, _, rfl, .inl holds⟩
  · cases stands with | bare same => exact ⟨_, rfl, _, rfl, .inr ⟨place, same, there⟩⟩

/-- The runtime's function that does a row past the machine's words. -/
def carried : Row → Option String
  | .below => key% "carried_below (int, int) -> bool" | .not_above => key% "carried_not_above (int, int) -> bool"
  | .above => key% "carried_above (int, int) -> bool" | .not_below => key% "carried_not_below (int, int) -> bool"
  | .sum => key% "carried_sum (int, int) -> int" | .difference => key% "carried_difference (int, int) -> int" | .product => key% "carried_product (int, int) -> int"
  | .quotient => key% "carried_quotient (int, int) -> int" | .remainder => key% "carried_remainder (int, int) -> int"
  | _ => none
/-- What its forms leave: the row's result, as the runtime's words say it. -/
def Answers (ints : List Int) (value : Value) : Value → Prop
  | .int n => Kernel.Runtime.Stands ints n value
  | result => value = result
theorem carried_does {row : Row} {state : State} {bigs : List Int} {va vb : Value} (is : carried row = some key) (allowed : Allowed kept) (asked : row.asked a b) (room : row.kept kept a b) (one : inWord a = true ∨ a ∈ kept) (two : inWord b = true ∨ b ∈ kept)
    (numbering : Kernel.Runtime.Numbering state bigs) (few : bigs.length < 2 ^ 29) (is_a : Kernel.Runtime.Stands bigs a va) (is_b : Kernel.Runtime.Stands bigs b vb) :
    Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Runtime.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
  have big_a := allowed.room one
  have big_b := allowed.room two
  have mid_a : Kernel.Runtime.Fits (a.natAbs * 1000000000) := big_a.less (by omega)
  have low_a : Kernel.Runtime.Fits a.natAbs := big_a.less (by omega)
  have low_b : Kernel.Runtime.Fits b.natAbs := big_b.less (by omega)
  have result {n : Int} (same : row.gives a b = .int n) : Kernel.Runtime.Fits n.natAbs := (allowed.room (room n same)).less (by omega)
  have int {n : Int} (same : row.gives a b = .int n) (h : Calls Kernel.inWords key [va, vb] state (Kernel.Runtime.Computed state bigs n)) :
      Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Runtime.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
    refine h.then ?_
    rintro _ _ ⟨value, more, rfl, numbering', new, stands, _⟩
    exact ⟨value, more, rfl, numbering', fun m member => new m member ▸ room n same, by rw [same]; exact stands⟩
  have order {yes : Bool} (same : row.gives a b = .truth yes) (h : Calls Kernel.inWords key [va, vb] state (Kernel.New state fun _ value => value = .truth yes)) :
      Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Runtime.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
    refine h.then ?_
    rintro _ _ ⟨value, more, rfl, rfl, is⟩
    exact ⟨value, [], rfl, by rw [List.append_nil]; exact numbering.grown ⟨more, rfl⟩ rfl, nofun, by rw [same]; exact is⟩
  cases row <;> simp only [carried, Option.some.injEq, reduceCtorEq] at is <;> subst is
  · exact order rfl (Kernel.Runtime.carried_below_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.Runtime.carried_not_above_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.Runtime.carried_above_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.Runtime.carried_not_below_is numbering few is_a is_b low_a low_b)
  · exact int rfl (Kernel.Runtime.carried_sum_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.Runtime.carried_difference_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.Runtime.carried_product_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.Runtime.carried_quotient_is numbering few is_a is_b (asked.1 rfl) mid_a big_b)
  · exact int rfl (Kernel.Runtime.carried_remainder_is numbering few is_a is_b (asked.1 rfl) mid_a big_b)

/-- So each slow word that is one of them does its row. -/
theorem slow_is {row : Row} {signature : Signature} (allowed : Allowed kept) (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    (is : carried row = some key) {address : funcaddr} (at_address : m.FUNCS[signature.place.toNat]? = some address) (known : signature ∈ signatures.functions key) (takes : signature.takes = [.int, .int]) (gives : signature.gives = if row.compares then .truth else .int) :
    (layout.heap (machine (functions := functions) (first := first) kept apart)).Slow kept m row signature.place := by
  refine ⟨address, at_address, fun short ⟨asked, room⟩ ready one two h => ?_⟩
  obtain ⟨va, is_a, stands_a⟩ := word_read (kept := kept) (apart := apart) (numbers := runtime_from (Memory.turned _)) (fun _ _ h => h) one
  obtain ⟨vb, is_b, stands_b⟩ := word_read (kept := kept) (apart := apart) (numbers := runtime_from (Memory.turned _)) (fun _ _ h => h) two
  obtain ⟨s', vs, value, quiet, right, stands, h⟩ := runtime_called allowed carries known at_address (good := fun ints value => Answers ints value (row.gives _ _))
    (fun numbering few => carried_does is allowed asked room (machine_has ready one) (machine_has ready two) numbering few is_a is_b) short ready
    (takes ▸ .cons (one := [int64 _]) (more := [int64 _]) stands_a (.cons (more := []) stands_b .nil)) h
  rw [gives] at stands
  cases row <;> simp only [carried, reduceCtorEq] at is
  case below | not_above | above | not_below => cases right; cases stands; exact ⟨s', _, quiet, rfl, h⟩
  all_goals
    obtain ⟨v, rfl, whole⟩ := word_answered (kept := kept) (apart := apart) right stands
    exact ⟨s', v, quiet, whole, h⟩
rests_on slow_is
/-- And its function that reads a number's digits gives the number, of at most 63 of them. -/
theorem digits_are {signature : Signature} (allowed : Allowed kept) (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    {address : funcaddr} (at_address : m.FUNCS[signature.place.toNat]? = some address) (known : signature ∈ signatures.functions (key% "int_of_digits (text) -> int")) (takes : signature.takes = [.text]) (gives : signature.gives = .int) :
    (layout.heap (machine (functions := functions) (first := first) kept apart)).Counts m signature.place kept := by
  refine ⟨address, at_address, fun {_ _ _ _ v _ _ _ _ n} short member few ready is h => ?_⟩
  obtain ⟨s', vs, value, quiet, right, stands, h⟩ := runtime_called allowed carries known at_address (good := fun ints value => Kernel.Runtime.Stands ints n value) (values := [.text (toString n)]) (vs := [v])
    (fun numbering few' => by
      have length := Kernel.Runtime.decimals_length (by decide) few
      rw [Kernel.Runtime.numeral_is]
      refine (Kernel.Runtime.int_of_digits_is numbering few' (Kernel.Runtime.decimals_decimal n) (by omega) (List.length_pos_iff.mpr (Kernel.Runtime.decimals_some n))).then ?_
      rintro _ _ ⟨value, more, rfl, numbering', new, stands, _⟩
      rw [Kernel.Runtime.decimals_spell] at new stands
      exact ⟨value, more, rfl, numbering', fun m member' => .inr (new m member' ▸ member), stands⟩) short ready
    (takes ▸ .cons (one := [v]) (more := []) (.text is.turned) .nil) h
  rw [gives] at stands
  obtain ⟨v, rfl, word, rfl, holds⟩ := word_answered (kept := kept) (apart := apart) right stands
  exact ⟨s', word, quiet, holds, h⟩
rests_on digits_are
end
end Layout
end Language.Wasm
