/- What lets a block in types what its types say: its parameters and the indices of each type are types, each over those before, and each value of another type that a case holds is of a type over the parameters and the others before it, of a level that lies no higher than the block. All this with nothing supposed, though the rules judge it of variables.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import closed_rows
import fresh_variables
import licensed_patterns
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {types : Nat → Term} {body : Term} {keys : List Int}

/-! ### What a settled world is known to be -/

theorem World.Settled.nameless (settled : world.Settled) : world.Nameless where
  types _ _ known := (settled.whole.types _ _ known).names_none
  values _ _ _ known kind := (settled.whole.values _ _ _ known kind).names_none
  rules _ _ _ known kind _ among := (settled.whole.rules _ _ _ known kind _ among).names_none
  counting _ known := have each := settled.whole.counting _ known; ⟨(each _ (by simp)).names_none, (each _ (by simp)).names_none, (each _ (by simp)).names_none, (each _ (by simp)).names_none, (each _ (by simp)).names_none⟩
  signs _ _ known := (settled.whole.signs _ _ known).imp Fit.names_none Fit.names_none
  truths _ _ known := (settled.whole.truths _ _ known).imp Fit.names_none Fit.names_none
  text _ known := (settled.whole.literals _ known).names_none
  singles _ _ known := (settled.whole.structures _ _ known).1.names_none
theorem World.Nameless.bare (nameless : world.Nameless) : world.Bare := ⟨nameless.types, nameless.singles, nameless.text, fun _ known => (nameless.counting _ known).1⟩
theorem World.Settled.zeroed (settled : world.Settled) : world.Zeroed := fun _ known => let ⟨id, _, is, _⟩ := settled.whole.bare _ known _ (List.mem_cons_self ..); ⟨id, is⟩
theorem World.Settled.followed (settled : world.Settled) : world.Followed := fun _ known => let ⟨id, _, is, _⟩ := settled.whole.bare _ known _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); ⟨id, is⟩

/-! ### A function type of a row, gone into with variables -/

theorem gathered_read {count : Nat} {key : Int} : (Term.gathered false count (fun place => types (place + 1)) body).read key = .gathered false count (fun place => (types (place + 1)).standing [key] place) (body.standing [key] count) := by
  rw [Term.read, gathered_placed]; simp only [Nat.zero_add]; rfl
/-- What is left once so many are given is the rest of the row, each given these. -/
theorem Takes.standing {term rest : Term} (takes : Takes world h term keys rest) : ∀ {left : Nat} {types : Nat → Term} {body : Term}, term = .gathered false (keys.length + left) types body → rest = .gathered false left (fun place => (types (keys.length + place)).standing keys place) (body.standing keys left) := by
  induction takes with
  | rest => intro left types body is; rw [is]; simp [Term.standing, Term.placed_empty]
  | next _ _ _ ih =>
    intro left types body is
    rw [List.length_cons, Nat.add_right_comm, gathered_next] at is
    injection is with _ is
    rw [ih (by rw [is, gathered_read])]
    congr 1
    · funext place
      rw [List.length_cons, Nat.add_right_comm]
      exact (congrArg (fun depth => (Term.standing _ [_] depth).standing _ place) (Nat.add_comm _ place)).trans (standing_both (one := [_]))
    · rw [Nat.add_comm _ left]; exact standing_both (one := [_])
/-- Each variable a function type of a row is gone into with is of the type at its place, given those before. -/
theorem Opens.standing {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : ∀ {count : Nat} {types : Nat → Term} {body : Term}, term = .gathered false count types body → ∀ (place : Nat) one, place < count → entered[place]? = some one → h one.1 = some one.2 ∧ one.2 = (types place).standing ((entered.map (·.1)).take place) := by
  induction opens with
  | rest => intro _ _ _ _ _ _ _ is; cases is
  | @binder key _ _ inner _ known _ _ ih =>
    intro count types body is place one low there
    obtain ⟨count, rfl⟩ : ∃ more, count = more + 1 := ⟨count - 1, by omega⟩
    rw [gathered_next] at is
    injection is with first is
    cases place with
    | zero => cases there; exact ⟨known, by simp [Term.standing, Term.placed_empty, first]⟩
    | succ place =>
      obtain ⟨known, is⟩ := ih (by rw [is, gathered_read]) place one (by omega) there
      have few : ((inner.map (·.1)).take place).length = place := by have := (List.getElem?_eq_some_iff.mp there).1; simp at this ⊢; omega
      refine ⟨known, is.trans ?_⟩
      have := standing_both (t := types (place + 1)) (one := [key]) (other := (inner.map (·.1)).take place) (depth := 0)
      rwa [few, Nat.zero_add] at this

/-! ### Rows of parameters and indices -/

/-- Each type of a row whose function type is typed is one of some level, over those before it: so whatever takes what the row takes may be a function of it. -/
theorem row_fits (settled : world.Settled) {count : Nat} (bares : ∀ place, place < count → (types place).frees = []) (closed : ∀ place, place < count → (types place).loose ≤ place) (last : body.frees = []) {sort : Term} (typed : Typed world h (.gathered false count types body) sort) :
    Typed world .none (.gathered true count types (.sort .zero)) (.gathered false count types (.sort (.successor .zero))) := by
  let keys : List Int := (List.range count).map Int.ofNat
  have long : keys.length = count := by simp [keys]
  let row : Hypotheses := fun id => if 0 ≤ id ∧ id < count then some ((types id.toNat).standing (keys.take id.toNat)) else none
  have rowed : InRow row types keys := {
    distinct := by
      refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun i j _ _ less => ?_)
      simp only [keys, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]; omega
    known := fun place key is => by
      obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp is
      rw [long] at low
      simp only [row, keys, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]
      rw [ite_eq_left (by omega)]; rfl
    bare := fun place low => bares place (long ▸ low)
    closed := fun place low => closed place (long ▸ low) }
  have typed := (typed.unsupposed settled.nameless.bare (gathered_frees bares last)).1.later (after := row) nofun
  rw [← long] at typed ⊢
  exact rowed.function settled.nameless.bare (rowed.ranked settled.nameless.bare settled.nameless last typed) rfl rfl (Nat.zero_le _) .sort

/-! ### The fields of a case -/

/-- A term whose binders are numbered anew, given what stands for them there, is the term given what stands for them here. -/
theorem renumbered_placed {new : Nat → Nat} {there here : List Term} (same : ∀ index, index < here.length → new index < there.length ∧ there[there.length - 1 - new index]? = here[here.length - 1 - index]?) : ∀ {t : Term} {depth : Nat}, t.loose ≤ depth + here.length → (t.renumbered new depth).placed there depth = t.placed here depth := by
  intro t
  induction t with
  | bound index =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.renumbered, Term.placed]
    by_cases near : index < depth
    · simp only [near, ↓reduceIte]
    · obtain ⟨inside, is⟩ := same (index - depth) (by omega)
      rw [ite_eq_right near, ite_eq_right near, ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_left inside, ite_eq_left (by omega), is, List.getElem?_eq_getElem (by omega)]; rfl
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega)]
  | apply _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth low; simp only [Term.renumbered, Term.placed]; rw [ih low]
  | _ => intros; rfl
/-- Where nothing stands for what a term names it stays, however its binders are numbered. -/
theorem exchanged_none {for_ : Int → Option Term} {new : Nat → Nat} : ∀ {t : Term} {depth : Nat}, (∀ id, t.uses id → for_ id = none) → (t.renumbered new depth).exchanged for_ = t.renumbered new depth := by
  intro t
  induction t with
  | constant id => intro _ none_; simp [Term.renumbered, Term.exchanged, none_ id rfl]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ none_; simp only [Term.renumbered, Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr is)]
  | letIn _ _ _ ih jh kh => intro _ none_; simp only [Term.renumbered, Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr (.inl is)), kh fun id is => none_ id (.inr (.inr is))]
  | projection _ _ _ ih => intro _ none_; simp only [Term.renumbered, Term.exchanged]; rw [ih fun id is => none_ id (.inr is)]
  | _ => intros; rfl
namespace Pattern
variable {pattern : Pattern} {block : WrittenBlock}
/-- What a case holds of other types, one after the other, after the parameters. -/
def row (pattern : Pattern) (shape : Shape) (place : Nat) : Term := if place < pattern.params then pattern.param place else shape.field (place - pattern.params)
theorem among_row {function : Bool} {shape : Shape} {count : Nat} {body : Term} : pattern.among function shape count body = .gathered function (pattern.params + count) (pattern.row shape) body := gathered_both
theorem standing_none {keys : List Int} {id : Int} (apart : id ∉ pattern.types) : pattern.standing keys id = none := by
  rw [standing, show pattern.types.idxOf? id = none from List.idxOf?_eq_none_iff.mpr apart]; rfl
/-- Variables for what a case holds, those of other types alone. -/
def _root_.Language.Kernel.Shape.others (shape : Shape) (entered : List Int) : List Int := (shape.places false).map fun place => entered.getD place 0
/-- What the rules check a case with: a variable for each parameter and each value the case holds of another type, in a row; each of these types is of some level, those of the case's own of none that lies above the block. -/
structure Checked (pattern : Pattern) (world : World) (shape : Shape) (h : Hypotheses) (level : Level) (keys : List Int) : Prop where
  long : keys.length = pattern.params + shape.fields
  rowed : InRow h (pattern.row shape) keys
  ranks : ∀ place, place < keys.length → ∃ sort rank, Typed world h ((pattern.row shape place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort rank) ∧ (pattern.params ≤ place → level.Same .zero ∨ rank.AtMost level)
theorem _root_.Language.Kernel.LicensedBlock.checked (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) :
    ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∀ (at_ : Nat) shape, kin.cases[at_]? = some shape → ∃ h keys, pattern.Checked world shape h frame.level keys := by
  obtain ⟨h, entered, first, _, first_is, long, _, opens, _, parameters, count, _, each⟩ := licensed.right
  have params : frame.parameters.length = pattern.params := by rw [parameters, List.length_map, count, writes.parameters]
  intro place kin there at_ shape shape_is
  have among : kin ∈ pattern.kinds := List.mem_of_getElem? there
  have inside : shape ∈ kin.cases := List.mem_of_getElem? shape_is
  -- the parameters stand in a row
  obtain ⟨first_, first_there⟩ : ∃ kin, pattern.kinds[0]? = some kin := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp there).1; omega)⟩
  obtain ⟨_, is, header, _⟩ := writes.each 0 first_ first_there
  cases first_is.symm.trans is
  have parameter := opens.standing header
  rw [← parameters] at parameter
  -- so do they and all the case holds
  obtain ⟨type, type_is, _, _, written⟩ := writes.each place kin there
  obtain ⟨_, cases_, _, all, cased⟩ := each place type type_is
  obtain ⟨case, case_is, given_⟩ := written at_ shape shape_is
  have low := (List.getElem?_eq_some_iff.mp case_is).1
  have checked := cased at_ case _ case_is (List.getElem?_eq_getElem (all ▸ low))
  rw [given_ _ (long.trans writes.long)] at checked
  obtain ⟨after, opened, rest, _, _, takes, opens, distinct, count_, _, _, fields⟩ := checked.ends
  have at_low := (List.getElem?_eq_some_iff.mp there).1
  have keys_long : frame.types.length = pattern.kinds.length := long.trans writes.long
  have size : opened.length = shape.size := by
    have := checked.counts.1; rw [Pattern.case_spans single keys_long at_low, params] at this; omega
  let entered_ := opened.map (·.1)
  let exchange := Term.exchanged (pattern.standing frame.types)
  have whole : exchange (pattern.case_type place shape) = .gathered false (frame.parameters.length + shape.size) (fun at_ => if at_ < pattern.params then exchange (pattern.param at_) else exchange (pattern.lies shape 0 (at_ - pattern.params))) (exchange (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0))) := by
    simp only [exchange, case_type]; rw [exchanged_gathered, exchanged_gathered, params]; exact gathered_both
  have held := opens.standing (takes.standing whole)
  have held : ∀ (at_ : Nat) one, opened[at_]? = some one → h one.1 = some one.2 ∧ one.2 = (exchange (pattern.lies shape 0 at_)).standing (frame.parameters ++ entered_.take at_) := fun at_ one there => by
    have low := (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨known, is⟩ := held at_ one (by omega) there
    refine ⟨known, is.trans ?_⟩
    rw [ite_eq_right (by omega), show frame.parameters.length + at_ - pattern.params = at_ by omega]
    have few : (entered_.take at_).length = at_ := by simp [entered_]; omega
    have := standing_both (t := exchange (pattern.lies shape 0 at_)) (one := frame.parameters) (other := entered_.take at_) (depth := 0)
    rwa [few, Nat.zero_add] at this
  have others_long : (shape.others entered_).length = shape.fields := List.length_map _
  -- each value of another type has the type stated of it, over the others before it
  have other : ∀ at_ (low : at_ < shape.fields), ∃ one, opened[(shape.places false)[at_]]? = some one ∧ (shape.others entered_)[at_]? = some one.1 ∧ h one.1 = some one.2 ∧ one.2 = (shape.field at_).standing (frame.parameters ++ (shape.others entered_).take at_) := fun at_ low => by
    have inside_ : (shape.places false)[at_] < opened.length := size ▸ Shape.places_low (own := false) ⟨at_, low⟩
    have there := List.getElem?_eq_getElem inside_
    obtain ⟨known, is⟩ := held _ _ there
    refine ⟨_, there, ?_, known, is.trans ?_⟩
    · simp only [Shape.others, List.getElem?_map, List.getElem?_eq_getElem low, Option.map_some, List.getD_eq_getElem?_getD, entered_, there, Option.getD_some]
    rw [show pattern.lies shape 0 (shape.places false)[at_] = _ from lies_field (gap := 0) (⟨at_, low⟩ : Fin shape.fields)]
    simp only [exchange, Shape.seen, Shape.seen_in]
    rw [exchanged_none fun id is => standing_none (names.fields kin among shape inside at_ low id is)]
    have before : shape.before false (shape.places false)[at_] = at_ := Shape.before_at (own := false) ⟨at_, low⟩
    simp only [Fin.getElem_fin, before]
    refine renumbered_placed (fun index few => ?_) ?_
    · simp only [List.length_map, List.length_append, List.length_take, others_long, params] at few ⊢
      have taken : min (shape.places false)[at_] entered_.length = (shape.places false)[at_] := by simp [entered_]; omega
      rw [taken]
      rw [Nat.min_eq_left (Nat.le_of_lt low)] at few ⊢
      split
      · next near =>
        have place_low : at_ - 1 - index < (shape.places false).length := by show _ < shape.fields; omega
        have early : (shape.places false)[at_ - 1 - index] < (shape.places false)[at_] := List.pairwise_iff_getElem.mp Shape.places_sorted _ _ place_low low (by omega)
        have : (shape.places false).getD (at_ - 1 - index) 0 = (shape.places false)[at_ - 1 - index] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem place_low]; rfl
        rw [this]
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_take, List.getElem?_take, params, ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show pattern.params + at_ - 1 - index - pattern.params = at_ - 1 - index by omega, show pattern.params + (shape.places false)[at_] - 1 - ((shape.places false)[at_] - 1 - (shape.places false)[at_ - 1 - index]) - pattern.params = (shape.places false)[at_ - 1 - index] by omega]
        simp only [Shape.others, List.getElem?_map, List.getElem?_eq_getElem place_low, Option.map_some, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (l := entered_) (by simp [entered_]; omega)]; rfl
      · next far =>
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        congr 2; omega
    · have := (said.fields kin among shape inside at_ low).1
      simp only [List.length_map, List.length_append, List.length_take, others_long, params]; omega
  have at_other : ∀ {at_ : Nat} (low : at_ < shape.fields), ((frame.parameters ++ shape.others entered_).take (pattern.params + at_)) = frame.parameters ++ (shape.others entered_).take at_ := fun low => by rw [List.take_append, List.take_of_length_le (by omega), params, Nat.add_sub_cancel_left]
  have at_parameter : ∀ {at_ : Nat} (low : at_ < pattern.params), ((frame.parameters ++ shape.others entered_).take at_) = frame.parameters.take at_ := fun low => List.take_append_of_le_length (by omega)
  have keys_are : (frame.parameters ++ shape.others entered_).length = pattern.params + shape.fields := by rw [List.length_append, params, others_long]
  have bares : ∀ at_, at_ < pattern.params + shape.fields → (pattern.row shape at_).frees = [] ∧ (pattern.row shape at_).loose ≤ at_ := fun at_ low => by
    unfold row; split
    · next near => exact ⟨(said.params at_ near).2.1, (said.params at_ near).1⟩
    · next far => have := said.fields kin among shape inside (at_ - pattern.params) (by omega); exact ⟨this.2.1, by have := this.1; omega⟩
  have first_ones : ∀ (at_ : Nat) key, frame.parameters[at_]? = some key → h key = some ((pattern.param at_).standing (frame.parameters.take at_)) := fun at_ key is => by
    rw [parameters, List.getElem?_map] at is
    obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨known, type_⟩ := parameter at_ one (by have := (List.getElem?_eq_some_iff.mp one_is).1; rw [parameters, List.length_map] at params; omega) one_is
    exact known.trans (congrArg some type_)
  have start : InRow h pattern.param frame.parameters := {
    distinct := (List.nodup_append.mp distinct).1
    known := first_ones
    bare := fun at_ low => (said.params at_ (params ▸ low)).2.1
    closed := fun at_ low => (said.params at_ (params ▸ low)).1 }
  refine ⟨h, frame.parameters ++ shape.others entered_, keys_are, ?_, ?_⟩
  · refine ⟨?_, fun at_ key is => ?_, fun at_ low => (bares at_ (keys_are ▸ low)).1, fun at_ low => (bares at_ (keys_are ▸ low)).2⟩
    · obtain ⟨one, two, apart⟩ := List.nodup_append.mp distinct
      have there_are : (shape.others entered_).length = (shape.places false).length := List.length_map _
      have at_place : ∀ (at_ : Nat) (low : at_ < (shape.others entered_).length), ∃ inside : (shape.places false)[at_]'(there_are ▸ low) < entered_.length, (shape.others entered_)[at_] = entered_[(shape.places false)[at_]'(there_are ▸ low)] := fun at_ low => by
        have low_ : at_ < (shape.places false).length := there_are ▸ low
        have inside_ : (shape.places false)[at_] < entered_.length := by have := Shape.places_low (own := false) ⟨at_, low_⟩; simp only [Fin.getElem_fin] at this; simp only [entered_, List.length_map]; omega
        exact ⟨inside_, by simp only [Shape.others, List.getElem_map]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside_]; rfl⟩
      refine List.nodup_append.mpr ⟨one, List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun i j low low' less => ?_), fun key among other among' => ?_⟩
      · obtain ⟨_, is⟩ := at_place i low; obtain ⟨_, is'⟩ := at_place j low'
        rw [is, is']
        exact List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp two) _ _ _ _ (List.pairwise_iff_getElem.mp Shape.places_sorted _ _ _ _ less)
      · obtain ⟨at_, low, rfl⟩ := List.getElem_of_mem among'
        obtain ⟨_, is⟩ := at_place at_ low
        exact is ▸ apart key among _ (List.getElem_mem _)
    · by_cases near : at_ < pattern.params
      · rw [at_parameter near, row, ite_eq_left near]
        rw [List.getElem?_append_left (by omega)] at is
        exact first_ones at_ key is
      · obtain ⟨more, rfl⟩ : ∃ more, at_ = pattern.params + more := ⟨at_ - pattern.params, by omega⟩
        have low : more < shape.fields := by have := (List.getElem?_eq_some_iff.mp is).1; omega
        rw [at_other low, row, ite_eq_right near, Nat.add_sub_cancel_left]
        rw [List.getElem?_append_right (by omega), params, Nat.add_sub_cancel_left] at is
        obtain ⟨one, _, same, known, type_⟩ := other more low
        cases is.symm.trans same
        exact known.trans (congrArg some type_)
  · intro at_ low
    by_cases near : at_ < pattern.params
    · rw [at_parameter near, row, ite_eq_left near]
      obtain ⟨⟨_, _, header_⟩, _⟩ := each 0 first first_is
      obtain ⟨_, _, typed, _⟩ := header_.lies
      rw [header, Pattern.header, ← params] at typed
      have first_among := List.mem_of_getElem? first_there
      obtain ⟨sort, rank, typed, becomes⟩ := start.ranked settled.nameless.bare settled.nameless (gathered_frees (fun at_ low => (said.indices _ first_among at_ low).2.1) rfl) typed at_ (by omega)
      exact ⟨sort, rank, typed, becomes, fun late => absurd late (by omega)⟩
    · obtain ⟨more, rfl⟩ : ∃ more, at_ = pattern.params + more := ⟨at_ - pattern.params, by omega⟩
      have low : more < shape.fields := by omega
      rw [at_other low, row, ite_eq_right near, Nat.add_sub_cancel_left]
      obtain ⟨one, there, _, _, type_⟩ := other more low
      obtain ⟨rank, ⟨sort, typed, becomes⟩, under, _⟩ := fields _ one.1 one.2 there
      exact ⟨sort, rank, type_ ▸ typed, becomes, fun _ => under⟩
/-- Given variables for the parameters and the others before it, the type of a value of another type has a level as its type as that is written, and not only once it is computed. -/
def Levelled (pattern : Pattern) (world : World) : Prop := ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → ∀ h keys sort, keys.length = pattern.params + place → InRow h (pattern.row shape) keys → Typed world h ((shape.field place).standing keys) sort → ∃ level, sort = .sort level
/-- The parameters of a block that is let in are types, each over those before it, and so are the indices of each of its types, over the parameters and those before: `Fits.params` and `Fits.indices`. -/
theorem _root_.Language.Kernel.LicensedBlock.headers_fit (settled : world.Settled) (writes : pattern.Writes block) (said : pattern.Says) (licensed : LicensedBlock world block frame found taken) :
    Typed world .none (.gathered true pattern.params pattern.param (.sort .zero)) (.gathered false pattern.params pattern.param (.sort (.successor .zero))) ∧
      ∀ kin ∈ pattern.kinds, Typed world .none (.gathered true pattern.params pattern.param (.gathered true kin.indices kin.index (.sort .zero))) (.gathered false pattern.params pattern.param (.gathered false kin.indices kin.index (.sort (.successor .zero)))) := by
  obtain ⟨h, _, _, _, first_is, _, _, _, _, _, _, _, each⟩ := licensed.right
  have header : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∃ sort, Typed world h (pattern.header kin) sort := fun place kin there => by
    obtain ⟨type, is, header, _⟩ := writes.each place kin there
    obtain ⟨⟨_, _, right⟩, _⟩ := each place type is
    obtain ⟨_, sort, typed, _⟩ := right.lies
    exact ⟨sort, header ▸ typed⟩
  have index : ∀ kin ∈ pattern.kinds, ∀ place, place < kin.indices → (kin.index place).frees = [] := fun kin among place low => (said.indices kin among place low).2.1
  constructor
  · obtain ⟨kin, there⟩ : ∃ kin, pattern.kinds[0]? = some kin := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp first_is).1; rw [writes.long] at this; exact this)⟩
    obtain ⟨_, typed⟩ := header 0 kin there
    exact row_fits settled (fun place low => (said.params place low).2.1) (fun place low => (said.params place low).1) (gathered_frees (index kin (List.mem_of_getElem? there)) rfl) typed
  · intro kin among
    obtain ⟨place, _, rfl⟩ := List.getElem_of_mem among
    obtain ⟨_, typed⟩ := header place _ (List.getElem?_eq_getElem _)
    rw [Pattern.header, gathered_both] at typed
    rw [gathered_both, gathered_both]
    refine row_fits settled (fun at_ low => ?_) (fun at_ low => ?_) rfl typed
    · split
      · next near => exact (said.params at_ near).2.1
      · exact index _ among _ (by omega)
    · split
      · next near => exact (said.params at_ near).1
      · have := (said.indices _ among (at_ - pattern.params) (by omega)).1; omega
/-- Each value of another type that a case of a block that is let in holds is of a type over the parameters and the others before it, of a level that lies no higher than the block, unless that lies in Prop: `Fits.fields`, and what `Right.below` asks of the levels stated. -/
theorem _root_.Language.Kernel.LicensedBlock.fields_fit (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (levelled : pattern.Levelled world) (licensed : LicensedBlock world block frame found taken) :
    ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∃ rank : Nat → Level, ∀ place, place < shape.fields →
      Typed world .none (pattern.among true shape place (shape.field place)) (pattern.among false shape place (.sort (rank place))) ∧ ((∀ given, (rank place).value given ≤ pattern.level.value given) ∨ pattern.level.Same .zero) := by
  intro kin among shape inside
  obtain ⟨at_kin, _, rfl⟩ := List.getElem_of_mem among
  obtain ⟨at_shape, _, rfl⟩ := List.getElem_of_mem inside
  have there := List.getElem?_eq_getElem (l := pattern.kinds) ‹_›
  obtain ⟨h, keys, checked⟩ := licensed.checked settled writes single said names at_kin _ there at_shape _ (List.getElem?_eq_getElem _)
  have level := (licensed.pattern_found settled.zeroed settled.followed writes single said.own at_kin _ there).1
  generalize pattern.kinds[at_kin].cases[at_shape] = shape at *
  have each : ∀ place, ∃ rank : Level, place < shape.fields → Typed world .none (pattern.among true shape place (shape.field place)) (pattern.among false shape place (.sort rank)) ∧ ((∀ given, rank.value given ≤ pattern.level.value given) ∨ pattern.level.Same .zero) := fun place => by
    by_cases low : place < shape.fields
    · have most : pattern.params + place < keys.length := by rw [checked.long]; omega
      obtain ⟨sort, rank, typed, becomes, under⟩ := checked.ranks _ most
      rw [row, ite_eq_right (by omega), Nat.add_sub_cancel_left] at typed
      have long : (keys.take (pattern.params + place)).length = pattern.params + place := by rw [List.length_take]; omega
      obtain ⟨as_written, rfl⟩ := levelled _ among _ inside place low _ _ _ long (checked.rowed.first _) typed
      cases becomes.sort_still settled.zeroed rfl
      have made := (checked.rowed.first (pattern.params + place)).function settled.nameless.bare (fun before less => by
        obtain ⟨sort, rank, typed, becomes, _⟩ := checked.ranks before (by omega)
        exact ⟨sort, rank, by rwa [List.take_take, Nat.min_eq_left (by omega)], becomes⟩) (said.fields _ among _ inside place low).2.1 rfl (Nat.zero_le _) (type := .sort rank) typed
      rw [long, ← among_row, ← among_row] at made
      refine ⟨rank, fun _ => ⟨made, ?_⟩⟩
      exact (under (by omega)).symm.imp (fun most given => level given ▸ most given) fun zero given => (level given).trans (zero given)
    · exact ⟨.zero, fun less => absurd less low⟩
  exact ⟨fun place => (each place).choose, fun place low => (each place).choose_spec low⟩

/-! ### A block whose field has a level as its type only once computed -/

/-- The types above `Type`, as a level only once computed: the function that gives back what it is given, at `Type`. -/
def computed : Term := .apply (.lambda (.sort (.successor (.successor .zero))) (.bound 0)) (.sort (.successor .zero))
/-- A box over a parameter of that type, whose one case holds a value of it. -/
def boxed : Pattern := .alone [] (.successor .zero) 1 1 (fun _ => computed) 0 (fun _ => .sort .zero) [.bare 2 [none] (fun _ => .bound 0) fun _ => .successor .zero] 3 true true false
/-- Its type's variable, the parameter and the field. -/
def boxing : Hypotheses := ((Hypotheses.none.with 1 (.pi computed (.sort (.successor .zero)))).with 2 computed).with 3 (.free 2)
macro "fresh_box" listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [boxing, computed, Hypotheses.with, Hypotheses.none, Term.frees]))
theorem computed_typed {h : Hypotheses} : Typed world h computed (.sort (.successor (.successor .zero))) := by
  have same : Typed world h (.lambda (.sort (.successor (.successor .zero))) (.bound 0)) (.pi (.sort (.successor (.successor .zero))) (.sort (.successor (.successor .zero)))) :=
    .function .sort (key := 9) (by fresh []) (.free (key := 9) (type := .sort (.successor (.successor .zero))) (by simp [Hypotheses.with])) rfl
  exact .apply same (.here _) (fun _ at_ => .named at_) .sort (.here _)
/-- The rules let it in, in whatever world. -/
theorem boxed_licensed : LicensedBlock world boxed.written ⟨[1], [0], [2], .successor .zero⟩ [[⟨1, [], false⟩]] ⟨true, true, false⟩ where
  right := by
    have without {term : Term} (is : 1 ∉ term.frees) : term.Without [1] := fun key among => List.mem_singleton.mp among ▸ is
    have header : Typed world boxing (.pi computed (.sort (.successor .zero))) _ := .function_type computed_typed (key := 9) (by fresh_box []) .sort
    have made : Typed world boxing (.pi computed (.pi (.bound 0) (.apply (.free 1) (.bound 1)))) _ :=
      .pi computed_typed (.here _) (key := 9) (by fresh_box [1]) (.pi (.free (key := 9) rfl) .beta (key := 10) (by fresh_box [1, 9])
        (.apply (.free (key := 1) rfl) (.here _) (fun _ at_ => .named at_) (.free (key := 9) rfl) (.here _)) (.here _) fun _ => rfl) (.here _) fun _ => rfl
    refine ⟨boxing, [(2, computed)], _, .sort (.successor .zero), rfl, rfl, fun place key type is there => ?_, .binder rfl (by fresh_box []) .rest, by decide, rfl, rfl, rfl, fun place type there => ?_⟩
    · match place, is, there with
      | 0, is, there => cases is; cases there; rfl
    · match place, there with
      | 0, there =>
        cases there
        refine ⟨⟨0, rfl, ⟨_, _, header, .here _⟩, without (by decide), ⟨_, [], _, _, .next (.free rfl) (.here _) .rest, .rest, rfl, .here _, fun _ => rfl⟩, rfl, ⟨nofun, trivial⟩⟩, _, rfl, rfl, fun at_ case facts is told => ?_⟩
        match at_, is, told with
        | 0, is, told =>
          cases is; cases told
          refine ⟨⟨_, _, made, .here _⟩, ⟨_, [(3, .free 2)], _, _, [], .next (.free rfl) (.here _) .rest, .binder rfl (by fresh_box [1, 2]) .rest, by decide, rfl, .here _, ⟨⟨1, rfl, rfl⟩, rfl, nofun⟩, fun at_ key field is => ?_⟩, rfl, ⟨nofun, trivial⟩⟩
          · match at_, is with
            | 0, is => cases is; exact ⟨_, ⟨_, .free rfl, .beta⟩, .inr fun _ => Nat.le_refl _, .without (.here _) (without (by decide)), nofun⟩
  anywhere _ := .inl fun _ => Nat.succ_ne_zero _
  plain _ := ⟨_, rfl, rfl, rfl⟩
  k := nofun
/-- That a block is let in does not give this: the rules let this one in, in whatever world, and the type its case holds a value of is a level's only once computed. -/
theorem levelled_fails : boxed.Writes boxed.written ∧ (∃ frame found, LicensedBlock world boxed.written frame found ⟨true, true, false⟩) ∧ ¬ boxed.Levelled world := by
  refine ⟨written_writes fun place kin there shape inside => ?_, ?_, fun levelled => ?_⟩
  · match place, there with
    | 0, there => cases there; cases List.mem_singleton.mp inside; decide
  · exact ⟨_, _, boxed_licensed⟩
  · have rowed : InRow (Hypotheses.none.with 2 computed) (boxed.row (.bare 2 [none] (fun _ => .bound 0) fun _ => .successor .zero)) [2] := {
      distinct := by simp
      known := fun place key is => by
        match place, is with
        | 0, is => cases is; rfl
      bare := fun place low => by
        obtain rfl : place = 0 := by simpa using low
        rfl
      closed := fun place low => by
        obtain rfl : place = 0 := by simpa using low
        exact Nat.le_refl _ }
    obtain ⟨_, is⟩ := levelled _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) 0 (by decide) _ [2] computed rfl rowed (.free (key := 2) (by simp [Hypotheses.with]))
    cases is
#print axioms LicensedBlock.headers_fit
#print axioms LicensedBlock.fields_fit
#print axioms levelled_fails
end Pattern
end Language.Kernel
