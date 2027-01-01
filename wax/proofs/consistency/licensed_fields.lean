/- What lets a block in types what its types say: its parameters and the indices of each type are types, each over those before, and each value of another type that a case holds is of a type over the parameters and the others before it, of a level that lies no higher than the block. All this with nothing supposed, though the rules judge it of variables.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import closed_rows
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

/-- A variable that a function type is gone into with may be given to it. -/
theorem Opens.takes {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : Takes world h term (entered.map (·.1)) rest := by
  induction opens with
  | rest => exact .rest
  | binder known _ _ ih => exact .next (.free known) (.here _) ih
/-- What is left of a function type that is typed, once it is gone into, is typed too, and of some level where the function type is. -/
theorem Opens.typed (bare : world.Bare) (nameless : world.Nameless) {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : ∀ {sort : Term} {level : Level}, Typed world h term sort → Becomes world h sort (.sort level) → ∃ sort level, Typed world h rest sort ∧ Becomes world h sort (.sort level) := by
  induction opens with
  | rest => exact fun typed is => ⟨_, _, typed, is⟩
  | binder known fresh _ ih =>
    intro _ _ typed _
    obtain ⟨_, _, _, _, _, _, _, _, _, fresh', inner, inner_, _⟩ := typed.pi_parted
    obtain ⟨_, typed, becomes⟩ := inner.reopened bare nameless fresh' (fun term among reached => (fresh.apart term among _ reached).1 rfl) known fun _ _ _ _ _ is => is
    exact ih typed (becomes _ inner_)
theorem Term.Asks.names {key : Int} : ∀ {place : Nat} {t : Term}, t.Asks key place → key ∈ t.frees := by
  intro place
  induction place with
  | zero => intro t asks; cases t <;> first | exact asks.elim | exact List.mem_append_left _ (Term.EndsAt.named asks)
  | succ place ih => intro t asks; cases t <;> first | exact asks.elim | exact List.mem_append_right _ (ih asks)
/-- A variable that what stands at a place names is none of those before it, nor its own. -/
theorem Opens.apart {key : Int} {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : ∀ {place : Nat}, term.Asks key place → ∀ (before : Nat) one, before ≤ place → entered[before]? = some one → one.1 ≠ key := by
  induction opens with
  | rest => intro _ _ _ _ _ is; cases is
  | @binder first domain body _ _ _ fresh _ ih =>
    intro place asks before one low is
    have here {term : Term} (among : term ∈ [domain, body]) (is : key ∈ term.frees) : first ≠ key := ((fresh.apart _ among key (.named is)).1).symm
    cases before with
    | zero =>
      cases is
      cases place with
      | zero => exact here (List.mem_cons_self ..) (Term.EndsAt.named asks)
      | succ place => exact here (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (Term.Asks.names asks)
    | succ before =>
      cases place with
      | zero => omega
      | succ place => exact ih (Term.Asks.placed (t := _) (depth := 0) asks) before one (by omega) is
/-- And a variable that it ends in is none of them. -/
theorem Opens.apart_end {key : Int} {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : term.EndsAt key → ∀ one ∈ entered, one.1 ≠ key := by
  induction opens with
  | rest => exact fun _ => nofun
  | binder _ fresh _ ih =>
    intro ends one among
    rcases List.mem_cons.mp among with rfl | among
    · exact ((fresh.apart _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) key (.named (Term.EndsAt.named (t := _) ends))).1).symm
    · exact ih (Term.EndsAt.placed (t := _) (depth := 0) ends) one among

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
  exact rowed.function settled.nameless.bare (rowed.ranked settled.nameless.bare settled.nameless none_outside (fun _ _ => id) (last := body) (fun id is => by rw [last] at is; cases is) typed) rfl rfl (Nat.zero_le _) .sort

/-! ### The fields of a case -/

theorem renumbered_frees {new : Nat → Nat} : ∀ {t : Term} {depth : Nat}, (t.renumbered new depth).frees = t.frees := by
  intro t; induction t <;> intro depth <;> simp_all [Term.renumbered, Term.frees]
/-- What a term names with others in the place of constants, it named itself or one of these does. -/
theorem exchanged_frees {for_ : Int → Option Term} {id : Int} : ∀ {t : Term}, id ∈ (t.exchanged for_).frees → id ∈ t.frees ∨ ∃ constant value, for_ constant = some value ∧ id ∈ value.frees := by
  intro t
  induction t with
  | constant constant levels =>
    intro is; simp only [Term.exchanged] at is
    cases there : for_ constant with
    | none => rw [there] at is; cases is
    | some value => rw [there] at is; exact .inr ⟨constant, value, there, is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro is; exact (List.mem_append.mp is).elim (fun is => (ih is).imp_left (List.mem_append_left _)) fun is => (jh is).imp_left (List.mem_append_right _)
  | letIn _ _ _ ih jh kh => intro is; exact (List.mem_append.mp is).elim (fun is => (List.mem_append.mp is).elim (fun is => (ih is).imp_left fun is => List.mem_append_left _ (List.mem_append_left _ is)) fun is => (jh is).imp_left fun is => List.mem_append_left _ (List.mem_append_right _ is)) fun is => (kh is).imp_left (List.mem_append_right _)
  | projection _ _ _ ih => exact fun is => ih is
  | _ => exact fun is => .inl is
/-- Where nothing stands for what a term names it stays. -/
theorem exchanged_none {for_ : Int → Option Term} : ∀ {t : Term}, (∀ id, t.uses id → for_ id = none) → t.exchanged for_ = t := by
  intro t
  induction t with
  | constant id => intro none_; simp [Term.exchanged, none_ id rfl]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro none_; simp only [Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr is)]
  | letIn _ _ _ ih jh kh => intro none_; simp only [Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr (.inl is)), kh fun id is => none_ id (.inr (.inr is))]
  | projection _ _ _ ih => intro none_; simp only [Term.exchanged]; rw [ih fun id is => none_ id (.inr is)]
  | _ => intros; rfl
theorem renumbered_uses {new : Nat → Nat} {id : Int} : ∀ {t : Term} {depth : Nat}, (t.renumbered new depth).uses id ↔ t.uses id := by
  intro t; induction t <;> intro depth <;> simp_all [Term.renumbered, Term.uses]
namespace Pattern
variable {pattern : Pattern} {block : WrittenBlock}
/-- What a case holds of other types, one after the other, after the parameters. -/
def row (pattern : Pattern) (shape : Shape) (place : Nat) : Term := if place < pattern.params then pattern.param place else shape.field (place - pattern.params)
theorem among_row {function : Bool} {shape : Shape} {count : Nat} {body : Term} : pattern.among function shape count body = .gathered function (pattern.params + count) (pattern.row shape) body := gathered_both
theorem standing_none {values : List Term} {id : Int} (apart : id ∉ pattern.types) : pattern.standing values id = none := by
  rw [standing, show pattern.types.idxOf? id = none from List.idxOf?_eq_none_iff.mpr apart]; rfl
/-- Variables for what a case holds, those of other types alone. -/
def _root_.Language.Kernel.Shape.others (shape : Shape) (entered : List Int) : List Int := (shape.places false).map fun place => entered.getD place 0
/-- What is said over the parameters and the others before a place, seen from past values among which all that stands before it does, with more between these and the parameters, is what it is given the parameters and those others alone. -/
theorem _root_.Language.Kernel.Shape.seen_among {shape : Shape} {parameters middle held entered : List Int} (size : entered.length = shape.size) {place depth : Nat} (inside_ : place ≤ shape.size) (stand : ∀ at_, at_ < place → held[at_]? = entered[at_]?) {term : Term} (loose : term.loose ≤ depth + (shape.before false place + parameters.length)) :
    (shape.seen_in depth place held.length middle.length term).standing (parameters ++ middle ++ held) depth = term.standing (parameters ++ (shape.others entered).take (shape.before false place)) depth := by
  have others_long : (shape.others entered).length = shape.fields := List.length_map _
  have before_ : shape.before false place ≤ shape.fields := Shape.before_low
  refine renumbered_placed (fun index few => ?_) ?_
  · simp only [List.length_map, List.length_append, List.length_take, others_long] at few ⊢
    rw [Nat.min_eq_left before_] at few ⊢
    split
    · next near =>
      have low : shape.before false place - 1 - index < shape.fields := by omega
      have early : (shape.places false)[shape.before false place - 1 - index] < place := Shape.before_one (own := false) ⟨_, low⟩ (by show _ - 1 - index < _; omega)
      have : (shape.places false).getD (shape.before false place - 1 - index) 0 = (shape.places false)[shape.before false place - 1 - index] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]; rfl
      rw [this]
      have there := stand _ early
      have inside : (shape.places false)[shape.before false place - 1 - index] < held.length := by
        rw [List.getElem?_eq_getElem (l := entered) (by omega)] at there; exact (List.getElem?_eq_some_iff.mp there).1
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega), List.getElem?_take, ite_eq_left (by omega), List.length_append]
      rw [show parameters.length + shape.before false place - 1 - index - parameters.length = shape.before false place - 1 - index by omega, show parameters.length + middle.length + held.length - 1 - (held.length - 1 - (shape.places false)[shape.before false place - 1 - index]) - (parameters.length + middle.length) = (shape.places false)[shape.before false place - 1 - index] by omega]
      simp only [Shape.others, List.getElem?_map, List.getElem?_eq_getElem low, Option.map_some, List.getD_eq_getElem?_getD]
      rw [there, List.getElem?_eq_getElem (l := entered) (by omega)]; rfl
    · next far =>
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      congr 2; omega
  · simp only [List.length_map, List.length_append, List.length_take, others_long]; omega
theorem _root_.Language.Kernel.Shape.seen_standing {shape : Shape} {parameters entered : List Int} (size : entered.length = shape.size) {place depth : Nat} (inside_ : place ≤ shape.size) {term : Term} (loose : term.loose ≤ depth + (shape.before false place + parameters.length)) :
    (shape.seen_in depth place place 0 term).standing (parameters ++ entered.take place) depth = term.standing (parameters ++ (shape.others entered).take (shape.before false place)) depth := by
  have := Shape.seen_among (middle := []) (held := entered.take place) size inside_ (fun at_ low => by rw [List.getElem?_take, ite_eq_left low]) loose
  rwa [List.append_nil, List.length_take, Nat.min_eq_left (by omega)] at this
/-- A type of the block, a variable, at the parameters, so many binders out, and at these indices. -/
def given (pattern : Pattern) (key : Int) (depth : Nat) (indices : List Term) : Term := (Term.free key).applied (binders pattern.params depth ++ indices)
theorem standing_applied {f : Term} {front back : List Term} {keys : List Int} {depth : Nat} : (f.applied (front ++ back)).standing keys depth = (f.standing keys depth).applied (front.map (·.standing keys depth) ++ back.map (·.standing keys depth)) := by rw [Term.standing, applied_placed, List.map_append]
theorem binders_exchanged {count depth : Nat} {for_ : Int → Option Term} : (binders count depth).map (·.exchanged for_) = binders count depth := by simp [binders, Term.exchanged]
/-- So it is with a type of the block, at whatever indices that name none of these types. -/
theorem at_standing (distinct : pattern.types.Nodup) {types parameters entered : List Int} (long : types.length = pattern.kinds.length) (params : parameters.length = pattern.params) {shape : Shape} (size : entered.length = shape.size) {place : Nat} (inside_ : place ≤ shape.size) {which : Nat} (low : which < pattern.kinds.length)
    {depth count : Nat} {index : Nat → Term} (each : ∀ i, i < count → (index i).loose ≤ depth + (shape.before false place + parameters.length) ∧ ∀ id, (index i).uses id → id ∉ pattern.types) :
    ∃ key, types[which]? = some key ∧ ((pattern.at_type which (place + 0 + depth) ((List.range count).map fun i => shape.seen_in depth place place 0 (index i))).exchanged (pattern.standing (types.map .free))).standing (parameters ++ entered.take place) depth =
      (pattern.given key (shape.before false place + depth) ((List.range count).map index)).standing (parameters ++ (shape.others entered).take (shape.before false place)) depth := by
  obtain ⟨key, there, is⟩ := at_type_head distinct long low (depth := place + 0 + depth) (indices := (List.range count).map fun i => shape.seen_in depth place place 0 (index i))
  have others_long : (shape.others entered).length = shape.fields := List.length_map _
  have before_ : shape.before false place ≤ shape.fields := Shape.before_low
  refine ⟨key, there, ?_⟩
  rw [is, given, List.map_append, binders_exchanged]
  rw [standing_applied, standing_applied]
  refine congrArg (Term.free key).applied (congr (congrArg HAppend.hAppend ?_) ?_)
  · have one := binders_standing (first := parameters) (more := entered.take place) (depth := depth)
    have other := binders_standing (first := parameters) (more := (shape.others entered).take (shape.before false place)) (depth := depth)
    rw [List.length_take, Nat.min_eq_left (by omega), params] at one other
    exact one.trans other.symm
  · simp only [List.map_map]
    refine List.map_congr_left fun i among => ?_
    obtain ⟨loose, uses⟩ := each i (List.mem_range.mp among)
    simp only [Function.comp, Shape.seen_in]
    rw [exchanged_none fun id is => standing_none (uses id (renumbered_uses.mp is))]
    exact Shape.seen_standing size inside_ loose
/-- What the rules check a case with: a variable for each parameter and each value the case holds of another type, in a row; each of these types is of some level, those of the case's own of none that lies above the block. -/
structure Checked (pattern : Pattern) (world : World) (kin : Kin) (shape : Shape) (h : Hypotheses) (level : Level) (keys : List Int) : Prop where
  long : keys.length = pattern.params + shape.fields
  rowed : InRow h (pattern.row shape) keys
  ranks : ∀ place, place < keys.length → ∃ sort rank, Typed world h ((pattern.row shape place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort rank) ∧ (pattern.params ≤ place → level.Same .zero ∨ rank.AtMost level)
  /-- a value of the block's own types is of one that a variable of its own stands for, given the parameters and the others before it -/
  own : ∀ own, own < shape.holds → ∃ key, h key = some (pattern.header (pattern.kin (shape.kin own))) ∧ key ∉ keys.take (pattern.params + shape.before false (shape.own_at own)) ∧
    ∃ sort rank, Typed world h ((Term.gathered false (shape.arms own) (shape.arm own) (pattern.given key (shape.before false (shape.own_at own) + shape.arms own) ((List.range (pattern.kin (shape.kin own)).indices).map (shape.aim own)))).standing (keys.take (pattern.params + shape.before false (shape.own_at own)))) sort ∧
      Becomes world h sort (.sort rank) ∧ (level.Same .zero ∨ rank.AtMost level)
  /-- and so is what the case makes, given them all -/
  made : ∃ key, h key = some (pattern.header kin) ∧ key ∉ keys ∧ ∃ sort rank, Typed world h ((pattern.given key shape.fields ((List.range kin.indices).map shape.target)).standing keys) sort ∧ Becomes world h sort (.sort rank)
theorem _root_.Language.Kernel.LicensedBlock.checked (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) :
    ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∀ (at_ : Nat) shape, kin.cases[at_]? = some shape → ∃ h keys, pattern.Checked world kin shape h frame.level keys := by
  obtain ⟨h, entered, first, _, first_is, long, known_, opens, distinct_, parameters, count, _, each⟩ := licensed.right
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
  rw [given_ _ ((List.length_map _).trans (long.trans writes.long))] at checked
  obtain ⟨after, opened, rest, _, _, takes, opens, distinct, count_, _, _, fields⟩ := checked.ends
  have at_low := (List.getElem?_eq_some_iff.mp there).1
  have keys_long : frame.types.length = pattern.kinds.length := long.trans writes.long
  have size : opened.length = shape.size := by
    have := checked.counts.1; rw [Pattern.case_spans single keys_long at_low, params] at this; omega
  let entered_ := opened.map (·.1)
  let exchange := Term.exchanged (pattern.standing (frame.types.map .free))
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
    rw [exchanged_none fun id is => standing_none (names.fields kin among shape inside at_ low id (renumbered_uses.mp is))]
    have before : shape.before false (shape.places false)[at_] = at_ := Shape.before_at (own := false) ⟨at_, low⟩
    have := (Shape.seen_standing (shape := shape) (parameters := frame.parameters) (entered := entered_) (by simp [entered_, size]) (Nat.le_of_lt (size ▸ inside_)) (depth := 0) (term := shape.field at_) (by have := (said.fields kin among shape inside at_ low).1; rw [before, params]; omega))
    rw [before] at this
    exact this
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
  have typed_ : ∀ (which : Nat) key, which < pattern.kinds.length → frame.types[which]? = some key → h key = some (pattern.header (pattern.kin which)) := fun which key low is => by
    obtain ⟨type, there, header_, _⟩ := writes.each which _ (List.getElem?_eq_getElem low)
    rw [known_ which key type is there, header_, kin_is low]
  have size_ : entered_.length = shape.size := by simp [entered_, size]
  have asked := takes.standing whole
  -- all that stands before a place, and the others alone
  have rest_other : ∀ {count : Nat}, count ≤ shape.fields → ((frame.parameters ++ shape.others entered_).take (pattern.params + count)) = frame.parameters ++ (shape.others entered_).take count := fun low => by rw [List.take_append, List.take_of_length_le (by omega), params, Nat.add_sub_cancel_left]
  have none_other : ∀ (which key : Int) (place : Nat), key ∈ frame.types → (∀ (before : Nat) one, before < place → opened[before]? = some one → one.1 ≠ key) → key ∉ frame.parameters ++ (shape.others entered_).take (shape.before false place) := fun _ key place among apart is => by
    rcases List.mem_append.mp is with is | is
    · exact (List.nodup_append.mp distinct_).2.2 key among key (parameters ▸ is) rfl
    · obtain ⟨at_, low, same⟩ := List.getElem_of_mem is
      rw [List.length_take, others_long] at low
      have low_ : at_ < shape.fields := by omega
      obtain ⟨one, there, is, _⟩ := other at_ low_
      rw [List.getElem_take] at same
      rw [List.getElem?_eq_getElem (by omega), same] at is
      exact apart _ one (Shape.before_one (own := false) ⟨at_, low_⟩ (by show at_ < _; omega)) there (Option.some.inj is).symm
  refine ⟨h, frame.parameters ++ shape.others entered_, keys_are, ?_, ?_, fun own few => ?_, ?_⟩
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
      obtain ⟨sort, rank, typed, becomes⟩ := start.ranked settled.nameless.bare settled.nameless none_outside (fun _ _ => id) (Inside.bare (gathered_frees (fun at_ low => (said.indices _ first_among at_ low).2.1) rfl)) typed at_ (by omega)
      exact ⟨sort, rank, typed, becomes, fun late => absurd late (by omega)⟩
    · obtain ⟨more, rfl⟩ : ∃ more, at_ = pattern.params + more := ⟨at_ - pattern.params, by omega⟩
      have low : more < shape.fields := by omega
      rw [at_other low, row, ite_eq_right near, Nat.add_sub_cancel_left]
      obtain ⟨one, there, _, _, type_⟩ := other more low
      obtain ⟨rank, ⟨sort, typed, becomes⟩, under, _⟩ := fields _ one.1 one.2 there
      exact ⟨sort, rank, type_ ▸ typed, becomes, fun _ => under⟩
  · have place_is : shape.own_at own = (shape.places true)[own] := Shape.own_at_is ⟨own, few⟩
    have place_low : shape.own_at own < shape.size := by rw [place_is]; exact Shape.places_low (own := true) ⟨own, few⟩
    have turns : shape.turns[shape.own_at own]?.map Option.isSome = some true := by rw [place_is]; exact Shape.places_are.mp (List.getElem_mem few)
    have number : shape.before true (shape.own_at own) = own := by rw [place_is]; exact Shape.before_at (own := true) ⟨own, few⟩
    have which := said.own kin among shape inside own few
    have inside_ := size ▸ place_low
    have there := List.getElem?_eq_getElem inside_
    obtain ⟨_, is⟩ := held _ _ there
    obtain ⟨rank, ⟨sort, typed, becomes⟩, under, _⟩ := fields _ _ _ there
    have before_ : shape.before false (shape.own_at own) ≤ shape.fields := Shape.before_low
    obtain ⟨key, key_is, same⟩ := at_standing single keys_long params size_ (Nat.le_of_lt place_low) which (depth := shape.arms own) (count := (pattern.kin (shape.kin own)).indices) (index := shape.aim own)
      fun i less => ⟨by have := (said.aims kin among shape inside own few i less).1; rw [params]; omega, names.aims kin among shape inside own few i less⟩
    obtain ⟨other_key, other_is, asks⟩ := Pattern.case_asks (place := place) single keys_long turns (number.symm ▸ which)
    rw [number, key_is] at other_is
    cases other_is
    rw [← params] at asks
    have new := none_other 0 key (shape.own_at own) (List.mem_of_getElem? key_is) fun before one less is => opens.apart (takes.asks asks) before one (Nat.le_of_lt less) is
    refine ⟨key, typed_ _ key which key_is, by rwa [rest_other before_], sort, rank, ?_, becomes, under⟩
    rw [rest_other before_]
    refine (congrArg (Typed world h · sort) (is.trans ?_)).mp typed
    have held_ : pattern.lies shape 0 (shape.own_at own) = pattern.held shape own (shape.own_at own) 0 := by rw [lies, ite_eq_left turns, number]
    rw [held_, Pattern.held]
    simp only [exchange]
    rw [exchanged_gathered, Term.standing, Term.standing, gathered_placed, gathered_placed]
    refine gathered_same (by rw [Nat.zero_add]; exact same) fun at_ less => ?_
    rw [Shape.arms_seen, Shape.seen_in, exchanged_none fun id is => standing_none (names.arms kin among shape inside own few at_ less id (renumbered_uses.mp is))]
    rw [Nat.zero_add]
    exact Shape.seen_standing size_ (Nat.le_of_lt place_low) (term := shape.arm own at_) (depth := at_) (by have := (said.arms kin among shape inside own few at_ less).1; rw [params]; omega)
  · obtain ⟨_, _, typed, becomes⟩ := checked.lies
    rw [case_type, exchanged_gathered, exchanged_gathered, ← params] at typed
    have start := start.alike (others := fun at_ => exchange (pattern.param at_)) fun at_ low => (exchanged_none fun id is => standing_none (names.params at_ (params ▸ low) id is)).symm
    have outside : Closed h (· ∈ frame.types) := fun id type among is other at_ => by
      obtain ⟨which, low, rfl⟩ := List.getElem_of_mem among
      have low_ : which < pattern.kinds.length := keys_long ▸ low
      cases (typed_ which _ low_ (List.getElem?_eq_getElem low)).symm.trans is
      have kin_ := List.getElem_mem low_
      rw [kin_is low_, Pattern.header, gathered_frees (fun at_ less => (said.params at_ less).2.1) (gathered_frees (fun at_ less => (said.indices _ kin_ at_ less).2.1) rfl)] at at_; cases at_
    have exchanged_in {t : Term} (bare : t.frees = []) : Inside (· ∈ frame.types) (exchange t) := fun id is => by
      rcases exchanged_frees is with is | ⟨constant, value, there, is⟩
      · rw [bare] at is; cases is
      · simp only [Pattern.standing, Option.bind_eq_some_iff, List.getElem?_map, Option.map_eq_some_iff] at there
        obtain ⟨_, _, key, key_is, rfl⟩ := there
        cases List.mem_singleton.mp is; exact List.mem_of_getElem? key_is
    have at_bare {which depth : Nat} {indices : List Term} (each : ∀ index ∈ indices, index.frees = []) : (pattern.at_type which depth indices).frees = [] := List.eq_nil_iff_forall_not_mem.mpr fun id is => by
      rcases frees_applied.mp is with is | ⟨index, among, is⟩
      · cases is
      · rcases List.mem_append.mp among with among | among
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases is
        · rw [each index among] at is; cases is
    have last_ : (Term.gathered false shape.size (pattern.lies shape 0) (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0))).frees = [] := by
      have kin_is_ : pattern.kin place = kin := by rw [kin_is at_low]; exact (List.getElem?_eq_some_iff.mp there).2
      refine gathered_frees (fun at_ less => ?_) (at_bare fun index among' => ?_)
      · unfold Pattern.lies
        split
        · next turns =>
          have few : shape.before true at_ < shape.holds := Shape.before_holds turns
          refine gathered_frees (fun i less => by rw [Shape.arms_seen, Shape.seen_in, renumbered_frees]; exact (said.arms kin among shape inside _ few i less).2.1) (at_bare fun index among' => ?_)
          obtain ⟨i, less, rfl⟩ := List.mem_map.mp among'
          rw [Shape.seen_in, renumbered_frees]; exact (said.aims kin among shape inside _ few i (List.mem_range.mp less)).2.1
        · next other =>
          have turns : shape.turns[at_]?.map Option.isSome = some false := by
            rw [List.getElem?_eq_getElem less] at other ⊢; simpa using other
          obtain ⟨field, low, rfl⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
          have := Shape.before_at (own := false) ⟨field, low⟩
          simp only [Fin.getElem_fin] at this
          rw [this, Shape.seen, Shape.seen_in, renumbered_frees]; exact (said.fields kin among shape inside field low).2.1
      · obtain ⟨i, less, rfl⟩ := List.mem_map.mp among'
        rw [Shape.seen, Shape.seen_in, renumbered_frees]; exact (said.targets kin among shape inside i (kin_is_ ▸ List.mem_range.mp less)).2.1
    have last_in := exchanged_in last_
    simp only [exchange] at last_in
    rw [exchanged_gathered] at last_in
    obtain ⟨sort_, typed, level_⟩ := start.entered settled.nameless.bare settled.nameless outside (fun key among is => (List.nodup_append.mp distinct_).2.2 key is key (parameters ▸ among) rfl) last_in typed frame.parameters.length 0 rfl
    obtain ⟨_, becomes⟩ := level_ ⟨_, becomes⟩
    rw [List.take_length, gathered_none, Term.standing, gathered_placed] at typed
    have typed : Typed world h after sort_ := by
      rw [asked]
      refine (congrArg (Typed world h · sort_) (gathered_same ?_ fun at_ less => ?_)).mpr typed
      · rw [Nat.zero_add]
      · rw [ite_eq_right (by omega), show frame.parameters.length + at_ - pattern.params = 0 + at_ by omega]; simp only [Nat.zero_add]; rfl
    obtain ⟨sort, rank, typed, becomes⟩ := opens.typed settled.nameless.bare settled.nameless typed becomes
    have rest_is := (opens.takes (world := world)).standing (left := 0) (asked.trans (by rw [List.length_map, size, Nat.add_zero]))
    rw [gathered_none] at rest_is
    have rest_is := rest_is.trans ((congrArg (fun depth => (Term.standing _ frame.parameters depth).standing (opened.map (·.1))) (show shape.size = 0 + (opened.map (·.1)).length by rw [List.length_map, size, Nat.zero_add])).trans standing_both)
    obtain ⟨key, key_is, same⟩ := at_standing single keys_long params size_ (Nat.le_refl shape.size) at_low (depth := 0) (count := kin.indices) (index := shape.target)
      fun i less => ⟨by rw [params, Shape.before_end]; exact Nat.le_trans (said.targets kin among shape inside i less).1 (Nat.le_of_eq (Nat.zero_add _).symm), names.targets kin among shape inside i less⟩
    have kin_is_ : pattern.kin place = kin := by rw [kin_is at_low]; exact (List.getElem?_eq_some_iff.mp there).2
    rw [List.take_of_length_le (Nat.le_of_eq size_), Shape.before_end, List.take_of_length_le (Nat.le_of_eq others_long)] at same
    obtain ⟨other_key, other_is, head_⟩ := at_type_head single keys_long at_low (depth := shape.size) (indices := targets (pattern.kin place).indices shape shape.size 0)
    cases key_is.symm.trans other_is
    have new := none_other 0 key shape.size (List.mem_of_getElem? key_is) fun before one _ is => opens.apart_end (by rw [asked]; exact gathered_reaches (Term.EndsAt.placed (.of_head (by simp only [exchange]; rw [head_]; exact Term.head_applied _ _)))) one (List.mem_of_getElem? is)
    rw [Shape.before_end, List.take_of_length_le (Nat.le_of_eq others_long)] at new
    refine ⟨key, kin_is_ ▸ typed_ _ key at_low key_is, new, sort, rank, (congrArg (Typed world h · sort) (rest_is.trans ?_)).mp typed, becomes⟩
    rw [kin_is_]; exact same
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
theorem ranked_row {shape : Shape} {place : Nat} : (pattern.among · shape place) = (Term.gathered · (pattern.params + place) (pattern.row shape)) := funext fun _ => funext fun _ => among_row
/-- Each value of another type that a case of a block that is let in holds is of a type over the parameters and the others before it, of a level that lies no higher than the block, unless that lies in Prop: `Fits.fields`, and what `Right.below` asks of the levels stated. -/
theorem _root_.Language.Kernel.LicensedBlock.fields_fit (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) :
    ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∃ rank : Nat → Level, ∀ place, place < shape.fields →
      (shape.field place).Ranked world (pattern.among · shape place) (rank place) ∧ ((∀ given, (rank place).value given ≤ pattern.level.value given) ∨ pattern.level.Same .zero) := by
  intro kin among shape inside
  obtain ⟨at_kin, _, rfl⟩ := List.getElem_of_mem among
  obtain ⟨at_shape, _, rfl⟩ := List.getElem_of_mem inside
  have there := List.getElem?_eq_getElem (l := pattern.kinds) ‹_›
  obtain ⟨h, keys, checked⟩ := licensed.checked settled writes single said names at_kin _ there at_shape _ (List.getElem?_eq_getElem _)
  have level := (licensed.pattern_found settled.zeroed settled.followed writes single said.own at_kin _ there).1
  generalize pattern.kinds[at_kin].cases[at_shape] = shape at *
  have each : ∀ place, ∃ rank : Level, place < shape.fields → (shape.field place).Ranked world (pattern.among · shape place) rank ∧ ((∀ given, rank.value given ≤ pattern.level.value given) ∨ pattern.level.Same .zero) := fun place => by
    by_cases low : place < shape.fields
    · have most : pattern.params + place < keys.length := by rw [checked.long]; omega
      obtain ⟨sort, rank, typed, becomes, under⟩ := checked.ranks _ most
      rw [row, ite_eq_right (by omega), Nat.add_sub_cancel_left] at typed
      have long : (keys.take (pattern.params + place)).length = pattern.params + place := by rw [List.length_take]; omega
      have made := (checked.rowed.first (pattern.params + place)).rank settled.nameless.bare settled.closed (fun before less => by
        obtain ⟨sort, rank, typed, becomes, _⟩ := checked.ranks before (by omega)
        exact ⟨sort, rank, by rwa [List.take_take, Nat.min_eq_left (by omega)], becomes⟩) (said.fields _ among _ inside place low).2.1 typed becomes
      rw [long, ← ranked_row] at made
      refine ⟨rank, fun _ => ⟨made, ?_⟩⟩
      exact (under (by omega)).symm.imp (fun most given => level given ▸ most given) fun zero given => (level given).trans (zero given)
    · exact ⟨.zero, fun less => absurd less low⟩
  exact ⟨fun place => (each place).choose, fun place low => (each place).choose_spec low⟩
#print axioms LicensedBlock.headers_fit
#print axioms LicensedBlock.fields_fit
end Pattern
end Language.Kernel
