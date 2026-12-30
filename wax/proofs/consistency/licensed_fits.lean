/- A block that is let in fits where it is let in, as `Pattern.Fits` asks: what it says is typed there with nothing supposed, at the levels the rules find, and what it names is declared. The levels are no part of what is declared, so the block with these stated is the same.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import licensed_held
import linked
namespace Language.Kernel
variable {world : World} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}
theorem gathered_uses_type {function : Bool} {id : Int} {body : Term} : ∀ {count : Nat} {types : Nat → Term} {place : Nat}, place < count → (types place).uses id → (Term.gathered function count types body).uses id := by
  intro count
  induction count with
  | zero => intro _ _ low; omega
  | succ count ih =>
    intro types place low is
    rw [gathered_more]
    cases place with
    | zero => cases function <;> exact .inl is
    | succ place => have := ih (types := fun place => types (place + 1)) (by omega : place < count) is; cases function <;> exact .inr this
theorem gathered_uses {function : Bool} {id : Int} {body : Term} : ∀ {count : Nat} {types : Nat → Term}, body.uses id → (Term.gathered function count types body).uses id := by
  intro count
  induction count with
  | zero => exact fun is => is
  | succ count ih => intro types is; rw [gathered_more]; have := ih (types := fun place => types (place + 1)) is; cases function <;> exact .inr this
theorem applied_uses {id : Int} {one : Term} : ∀ {given : List Term} {function : Term}, one ∈ given → one.uses id → (function.applied given).uses id := by
  intro given
  induction given with
  | nil => intro _ among; cases among
  | cons first rest ih =>
    intro function among is
    rcases List.mem_cons.mp among with rfl | among
    · exact Term.uses_applied (given := rest) (function := .apply function _) (.inr is)
    · exact ih (function := .apply function first) among is
namespace Pattern
variable {pattern : Pattern} {block : WrittenBlock}
/-- What indices that a type takes name is declared where they are typed. -/
theorem Aimed.uses {kin : Kin} {shape : Shape} {count arms : Nat} {arm indices : Nat → Term} (aimed : pattern.Aimed world kin shape count arms arm indices) {i : Nat} (less : i < kin.indices) {id : Int} (is : (indices i).uses id) : world.declared id ≠ none :=
  Typed.uses aimed (gathered_uses (gathered_uses (gathered_uses (.inr (applied_uses (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr less, rfl⟩)) (renumbered_uses.mpr is))))))
/-- All that a block that is let in names, but for its own types, is declared there. -/
theorem _root_.Language.Kernel.LicensedBlock.names_fit (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) :
    pattern.Names fun id => world.declared id ≠ none := by
  obtain ⟨params, indices⟩ := licensed.headers_fit settled writes said
  have fields := licensed.fields_fit settled writes single said names
  have held := licensed.held_fit settled writes single said names
  exact {
    params := fun _ low _ is => params.uses (gathered_uses_type low is)
    indices := fun kin among _ low _ is => (indices kin among).uses (gathered_uses (gathered_uses_type low is))
    fields := fun kin among shape inside place low _ is => by
      obtain ⟨_, each⟩ := fields kin among shape inside
      obtain ⟨⟨_, typed, _⟩, _⟩ := each place low
      exact typed.uses (gathered_uses (gathered_uses is))
    arms := fun kin among shape inside own few place low _ is => by
      obtain ⟨⟨_, each⟩, _⟩ := (held kin among shape inside).1 own few
      obtain ⟨⟨_, typed, _⟩, _⟩ := each place low
      exact typed.uses (gathered_uses (gathered_uses (gathered_uses is)))
    aims := fun kin among shape inside own few _ less _ is => ((held kin among shape inside).1 own few).2.uses less is
    targets := fun kin among shape inside _ less _ is => (held kin among shape inside).2.uses less is }

/-! ### The levels stated of what a case holds -/

/-- The same case with these levels stated. -/
def _root_.Language.Kernel.Shape.leveled (rank : Shape → Nat → Level) (arm_rank : Shape → Nat → Nat → Level) (shape : Shape) : Shape := { shape with rank := rank shape, arm_rank := arm_rank shape }
/-- The same types with these levels stated, and whether they are propositions that hold what lies above them. -/
def leveled (rank : Shape → Nat → Level) (arm_rank : Shape → Nat → Nat → Level) (above : Bool) (pattern : Pattern) : Pattern := { pattern with above, kinds := pattern.kinds.map fun kin => { kin with cases := kin.cases.map (Shape.leveled rank arm_rank) } }
section
variable {rank : Shape → Nat → Level} {arm_rank : Shape → Nat → Nat → Level} {above : Bool}
theorem leveled_kin {place : Nat} : (pattern.leveled rank arm_rank above).kin place = { pattern.kin place with cases := (pattern.kin place).cases.map (Shape.leveled rank arm_rank) } := by
  simp only [kin, leveled, List.getD_eq_getElem?_getD, List.getElem?_map]; cases pattern.kinds[place]? <;> rfl
theorem leveled_at_type {place depth : Nat} {indices : List Term} : (pattern.leveled rank arm_rank above).at_type place depth indices = pattern.at_type place depth indices := by rw [at_type, leveled_kin]; rfl
theorem leveled_aims {shape : Shape} {own depth gap : Nat} : (pattern.leveled rank arm_rank above).aims (shape.leveled rank arm_rank) own depth gap = pattern.aims shape own depth gap := by rw [aims, leveled_kin]; rfl
theorem leveled_lies {shape : Shape} {gap place : Nat} : (pattern.leveled rank arm_rank above).lies (shape.leveled rank arm_rank) gap place = pattern.lies shape gap place := by
  simp only [lies, held, leveled_aims, leveled_at_type]; rfl
theorem leveled_case {place : Nat} {shape : Shape} : (pattern.leveled rank arm_rank above).case_type place (shape.leveled rank arm_rank) = pattern.case_type place shape := by
  rw [case_type, leveled_at_type, leveled_kin, show (pattern.leveled rank arm_rank above).lies (shape.leveled rank arm_rank) 0 = pattern.lies shape 0 from funext fun _ => leveled_lies]; rfl
/-- The rules let the same block in. -/
theorem Writes.leveled (writes : pattern.Writes block) : (pattern.leveled rank arm_rank above).Writes block where
  parameters := writes.parameters
  long := writes.long.trans (List.length_map _).symm
  each place kin there := by
    obtain ⟨kin, is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans there)
    obtain ⟨type, type_is, header, long, each⟩ := writes.each place kin is
    refine ⟨type, type_is, header, long.trans (List.length_map _).symm, fun at_ shape shape_is => ?_⟩
    obtain ⟨shape, stood, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans shape_is)
    obtain ⟨case, case_is, given_⟩ := each at_ shape stood
    refine ⟨case, case_is, fun keys long => ?_⟩
    rw [leveled_case, given_ keys (long.trans (List.length_map _))]
    congr 1; funext id; simp only [standing, types, Pattern.leveled, List.map_map]; rfl
/-- What is said of each case of the block is said of each with other levels. -/
theorem leveled_each {motive : Kin → Shape → Prop} (each : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, motive { kin with cases := kin.cases.map (Shape.leveled rank arm_rank) } (shape.leveled rank arm_rank)) : ∀ kin ∈ (pattern.leveled rank arm_rank above).kinds, ∀ shape ∈ kin.cases, motive kin shape := fun kin among shape inside => by
  obtain ⟨kin, listed, rfl⟩ := List.mem_map.mp among
  obtain ⟨shape, held, rfl⟩ := List.mem_map.mp inside
  exact each kin listed shape held
theorem leveled_kinds {motive : Kin → Prop} (each : ∀ kin ∈ pattern.kinds, motive { kin with cases := kin.cases.map (Shape.leveled rank arm_rank) }) : ∀ kin ∈ (pattern.leveled rank arm_rank above).kinds, motive kin := fun kin among => by
  obtain ⟨kin, listed, rfl⟩ := List.mem_map.mp among
  exact each kin listed
/-- They are the same types, cases and recursors. -/
theorem leveled_types : (pattern.leveled rank arm_rank above).types = pattern.types := by simp only [types, leveled, List.map_map]; rfl
theorem leveled_shapes : (pattern.leveled rank arm_rank above).shapes = pattern.shapes.map fun one => (one.1, one.2.leveled rank arm_rank) := by
  simp only [shapes, leveled, List.map_flatten]
  congr 1
  refine List.ext_getElem? fun place => ?_
  rw [List.getElem?_mapIdx, List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
  cases pattern.kinds[place]? <;> simp
theorem leveled_total : (pattern.leveled rank arm_rank above).total = pattern.total := by rw [total, leveled_shapes, List.length_map]
theorem leveled_count : (pattern.leveled rank arm_rank above).kinds.length = pattern.kinds.length := List.length_map _
theorem leveled_first {place : Nat} : (pattern.leveled rank arm_rank above).first place = pattern.first place := by simp only [first, leveled, ← List.map_take, List.map_map]; congr 2; funext _; exact List.length_map _
theorem leveled_motive : (pattern.leveled rank arm_rank above).motive = pattern.motive := funext fun place => by simp only [motive, leveled_kin, leveled_at_type]; rfl
theorem leveled_minor : (pattern.leveled rank arm_rank above).minor = pattern.minor := funext fun place => by
  rw [minor, minor, leveled_shapes, List.getElem?_map]
  cases pattern.shapes[place]? with
  | none => rfl
  | some one =>
    simp only [Option.map_some, leveled_count, leveled_aims, leveled_kin, show (pattern.leveled rank arm_rank above).lies (one.2.leveled rank arm_rank) = pattern.lies one.2 from funext fun _ => funext fun _ => leveled_lies]; rfl
theorem leveled_over {function : Bool} {body : Term} : (pattern.leveled rank arm_rank above).over function body = pattern.over function body := by rw [over, over, leveled_motive, leveled_minor, leveled_total, leveled_count]; rfl
theorem leveled_gap : (pattern.leveled rank arm_rank above).gap = pattern.gap := by rw [gap, leveled_total, leveled_count]; rfl
theorem leveled_recursor {place : Nat} : (pattern.leveled rank arm_rank above).recursor_type place = pattern.recursor_type place := by
  simp only [recursor_type, leveled_over, leveled_kin, leveled_gap, leveled_at_type, leveled_total, leveled_count]
theorem leveled_shared : (pattern.leveled rank arm_rank above).shared = pattern.shared := by rw [shared, leveled_total, leveled_count]; rfl
theorem leveled_rule {place : Nat} {shape : Shape} : (pattern.leveled rank arm_rank above).rule place (shape.leveled rank arm_rank) = pattern.rule place shape := by
  simp only [rule, leveled_over, leveled_gap, leveled_total, leveled_shared, leveled_aims, leveled_kin, show (pattern.leveled rank arm_rank above).lies (shape.leveled rank arm_rank) = pattern.lies shape from funext fun _ => funext fun _ => leveled_lies]; rfl
theorem leveled_block : (pattern.leveled rank arm_rank above).block = pattern.block := by
  simp only [block]
  refine congrArg (fun families => (⟨pattern.names, pattern.params, families, pattern.plain⟩ : Block)) (List.ext_getElem? fun place => ?_)
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, leveled, List.getElem?_map]
  cases pattern.kinds[place]? with
  | none => rfl
  | some kin => simp only [Option.map_some, family, List.map_map]; exact congrArg (fun cases_ => some (⟨kin.type, kin.indices, cases_⟩ : Family)) (List.map_congr_left fun shape _ => congrArg (Case.mk shape.id shape.size) leveled_case)
theorem leveled_added : (pattern.leveled rank arm_rank above).added = pattern.added := by
  simp only [added]
  congr 1
  refine List.ext_getElem? fun place => ?_
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, show (pattern.leveled rank arm_rank above).kinds = pattern.kinds.map _ from rfl, List.getElem?_map]
  cases pattern.kinds[place]? with
  | none => rfl
  | some kin =>
    simp only [Option.map_some, own, leveled_block, leveled_recursor, facts, leveled_first, leveled_shared, List.map_map]
    refine congrArg some (congr (congrArg HAppend.hAppend (congrArg (List.cons _) (List.map_congr_left fun shape _ => ?_))) (congrArg (fun rules => [(kin.recursor, (⟨pattern.levels, pattern.recursor_type place, .recursor ⟨kin.type, _, _, pattern.shared, kin.indices, rules, pattern.k⟩⟩ : Kernel.Declared), (none : Option Block))]) ?_))
    · simp only [Function.comp, leveled_case]; rfl
    · refine List.ext_getElem? fun at_ => ?_
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_map]
      cases kin.cases[at_]? with
      | none => rfl
      | some shape => exact congrArg some leveled_rule
theorem Declared.leveled (declared : pattern.Declared world) : (pattern.leveled rank arm_rank above).Declared world where
  each := by rw [leveled_added]; exact declared.each
  block := by rw [leveled_types, leveled_block]; exact declared.block
theorem Wider.leveled (wider : pattern.Wider) : (pattern.leveled rank arm_rank above).Wider := by
  rcases wider with some_ | some_ | ⟨kin, among, some_⟩
  · exact .inl some_
  · exact .inr (.inl (by rw [leveled_count]; exact some_))
  · refine .inr (.inr ⟨_, List.mem_map.mpr ⟨kin, among, rfl⟩, some_.imp_right (.imp (fun some_ => by rw [List.length_map]; exact some_) fun ⟨shape, inside, some_⟩ => ⟨_, List.mem_map.mpr ⟨shape, inside, rfl⟩, some_⟩)⟩)
theorem Says.leveled (said : pattern.Says) : (pattern.leveled rank arm_rank above).Says where
  params := said.params
  indices := leveled_kinds said.indices
  fields := leveled_each said.fields
  own := leveled_each fun kin among shape inside own few => by rw [leveled_count]; exact said.own kin among shape inside own few
  arms := leveled_each said.arms
  aims := leveled_each fun kin among shape inside own few i less => said.aims kin among shape inside own few i (by rw [leveled_kin] at less; exact less)
  targets := leveled_each said.targets
  level := said.level
end
/-- What `Pattern.Right` asks of how far a block is taken apart that the rules do not: where one that may be a proposition, of one case, goes into every level, it holds nothing, or it has no indices, no value of its own types and nothing that lies above it; and a type of one case without indices has the values of its block after the others, and as a proposition that holds what lies above it hides that and holds none of these. -/
structure Modest (pattern : Pattern) : Prop where
  anywhere : pattern.anywhere = true → ¬ (∀ given, pattern.level.value given ≠ 0) → ∀ kin shape, pattern.kinds = [kin] → kin.cases = [shape] → pattern.above = false ∧ (pattern.Lone kin shape ∨ pattern.Bare)
  plain : pattern.plain = true → pattern.above = false
  single : ∀ kin ∈ pattern.kinds, kin.indices = 0 → ∀ shape, kin.cases = [shape] → shape.places false = List.range shape.fields ∧ (pattern.above = true → shape.holds = 0 ∧ shape.Hidden)
/-- A block that is let in fits there, with the levels stated that the rules find: `Pattern.Fits`; and it is `Pattern.Right` where it is taken apart no further than the model can. -/
theorem _root_.Language.Kernel.LicensedBlock.fits (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) 
    (distinct : pattern.names.Nodup) (apart : pattern.ids.Nodup) (far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩) :
    ∃ rank arm_rank above, (pattern.leveled rank arm_rank above).Fits world ∧ ((pattern.leveled rank arm_rank above).Modest → (pattern.leveled rank arm_rank above).Right) := by
  classical
  obtain ⟨params, indices⟩ := licensed.headers_fit settled writes said
  have fields := licensed.fields_fit settled writes single said names
  have held := licensed.held_fit settled writes single said names
  have declared := licensed.names_fit settled writes single said names
  let Case (shape : Shape) : Prop := ∃ kin ∈ pattern.kinds, shape ∈ kin.cases
  have rank : ∀ shape, ∃ rank : Nat → Level, Case shape → ∀ place, place < shape.fields → (shape.field place).Ranked world (pattern.among · shape place) (rank place) ∧ ((∀ given, (rank place).value given ≤ pattern.level.value given) ∨ pattern.level.Same .zero) := fun shape => by
    by_cases is : Case shape
    · obtain ⟨kin, among, inside⟩ := is; exact (fields kin among shape inside).imp fun _ each _ => each
    · exact ⟨fun _ => .zero, fun there => absurd there is⟩
  have arm_rank : ∀ shape own, ∃ rank : Nat → Level, Case shape → own < shape.holds → ∀ place, place < shape.arms own → (shape.arm own place).Ranked world (fun function body => pattern.among function shape (shape.before false (shape.own_at own)) (.gathered function place (shape.arm own) body)) (rank place) ∧ ∀ given, (Level.imax (rank place) pattern.level).value given ≤ pattern.level.value given := fun shape own => by
    by_cases is : Case shape ∧ own < shape.holds
    · obtain ⟨⟨kin, among, inside⟩, few⟩ := is; exact ((held kin among shape inside).1 own few).1.imp fun _ each _ _ => each
    · exact ⟨fun _ => .zero, fun there few => absurd ⟨there, few⟩ is⟩
  let low : Prop := ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → ∀ given, ((rank shape).choose place).value given ≤ pattern.level.value given
  refine ⟨fun shape => (rank shape).choose, fun shape own => (arm_rank shape own).choose, decide ¬ low, ?_, fun modest => ?_⟩
  · exact {
      params
      indices := leveled_kinds fun kin among _ => indices kin among
      fields := leveled_each fun kin among shape inside place low => ((rank shape).choose_spec ⟨kin, among, inside⟩ place low).1
      arms := leveled_each fun kin among shape inside own few place low => ((arm_rank shape own).choose_spec ⟨kin, among, inside⟩ few place low).1
      aims := leveled_each fun kin among shape inside own few => by
        intro _; rw [leveled_kin]; exact ((held kin among shape inside).1 own few).2
      targets := fun kin among _ shape inside => leveled_each (rank := fun shape => (rank shape).choose) (arm_rank := fun shape own => (arm_rank shape own).choose) (motive := fun kin shape => Pattern.Aimed _ world kin shape shape.fields 0 (fun _ => .sort .zero) shape.target) (fun kin among shape inside => (held kin among shape inside).2) kin among shape inside
      names := {
        params := declared.params
        indices := leveled_kinds declared.indices
        fields := leveled_each declared.fields
        arms := leveled_each declared.arms
        aims := leveled_each fun kin among shape inside own few i less => declared.aims kin among shape inside own few i (by rw [leveled_kin] at less; exact less)
        targets := leveled_each declared.targets } }
  · have zero : (decide ¬ low) = true → pattern.level.Same .zero := fun is => Decidable.byContradiction fun some_ => of_decide_eq_true is fun kin among shape inside place few => (((rank shape).choose_spec ⟨kin, among, inside⟩ place few).2).resolve_right some_
    have flat (never : ∀ given, pattern.level.value given ≠ 0) : (decide ¬ low) = false := Bool.eq_false_iff.mpr fun above => never (fun _ => 0) (zero above _)
    obtain ⟨k, plain, anywhere⟩ := licensed.pattern_far settled.zeroed settled.followed (writes.leveled (rank := fun shape => (rank shape).choose) (arm_rank := fun shape own => (arm_rank shape own).choose) (above := decide ¬ low)) (by rw [leveled_types]; exact single) said.leveled.own far
    exact {
      said := said.leveled
      distinct
      apart := by rw [ids, leveled_added]; exact apart
      below := leveled_each fun kin among shape inside place few => (Decidable.em low).imp (fun is => is kin among shape inside place few) decide_eq_true
      arms_below := leveled_each fun kin among shape inside own few place less => ((arm_rank shape own).choose_spec ⟨kin, among, inside⟩ few place less).2
      above := zero
      anywhere := fun is => by
        by_cases never : ∀ given, pattern.level.value given ≠ 0
        · exact ⟨flat never, .inl never⟩
        rcases anywhere is with never' | ⟨kin, one, none_⟩ | ⟨kin, shape, _, one, case_, _⟩
        · exact absurd never' never
        · refine ⟨decide_eq_false (not_not_intro fun other among shape inside => ?_), .inr (.inl ⟨kin, one, none_⟩)⟩
          have there := (List.mem_map (f := fun kin : Kin => { kin with cases := kin.cases.map (Shape.leveled (fun shape => (rank shape).choose) fun shape own => (arm_rank shape own).choose) })).mpr ⟨other, among, rfl⟩
          rw [show List.map _ pattern.kinds = [kin] from one] at there
          cases List.mem_singleton.mp there
          rw [List.map_eq_nil_iff.mp none_] at inside; cases inside
        · obtain ⟨apart, is⟩ := modest.anywhere is never kin shape one case_
          exact ⟨apart, .inr (.inr (is.imp (fun is => ⟨kin, shape, is⟩) id))⟩
      k
      plain := fun is => ⟨modest.plain is, plain is⟩
      single := modest.single }

/-! ### In another world -/

theorem _root_.Language.Kernel.Term.Ranked.wider {larger : World} (within : world.Within larger) {over : Bool → Term → Term} {term : Term} {rank : Level} (ranked : term.Ranked world over rank) : term.Ranked larger over rank :=
  let ⟨sort, typed, same⟩ := ranked; ⟨sort, typed.wider within, same.wider within⟩
/-- What fits in a world fits in each that has all it has. -/
theorem Fits.wider {larger : World} (within : world.Within larger) (fits : pattern.Fits world) : pattern.Fits larger where
  params := fits.params.wider within
  indices kin among some_ := (fits.indices kin among some_).wider within
  fields kin among shape inside place low := (fits.fields kin among shape inside place low).wider within
  arms kin among shape inside own few place low := (fits.arms kin among shape inside own few place low).wider within
  aims kin among shape inside own few some_ := Typed.wider within (fits.aims kin among shape inside own few some_)
  targets kin among some_ shape inside := Typed.wider within (fits.targets kin among some_ shape inside)
  names := fits.names.wider fun id known => by
    obtain ⟨⟨_, _, _⟩, is⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨_, is, _⟩ := within.declared is
    rw [is]; nofun
/-- So a block that is let in is one of the layers of a world that has it, where the world before that layer has all that the block was let in by. -/
theorem _root_.Language.Kernel.LicensedBlock.layer {settled_ before : World} (settled : settled_.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock settled_ block frame found taken)
    (distinct : pattern.names.Nodup) (apart : pattern.ids.Nodup) (far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩) (declared : pattern.Declared world) (wider : pattern.Wider) (within : settled_.Within before) :
    ∃ rank arm_rank above, (pattern.leveled rank arm_rank above).added = pattern.added ∧ ((pattern.leveled rank arm_rank above).Modest → (Layer.types (pattern.leveled rank arm_rank above)).Fits world before) := by
  obtain ⟨rank, arm_rank, above, fits, right⟩ := licensed.fits settled writes single said names distinct apart far
  exact ⟨rank, arm_rank, above, leveled_added, fun modest => ⟨right modest, declared.leveled, wider.leveled, fits.wider within⟩⟩
#print axioms LicensedBlock.names_fit
#print axioms LicensedBlock.fits
#print axioms LicensedBlock.layer
end Pattern
end Language.Kernel
