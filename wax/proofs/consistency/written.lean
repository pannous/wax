/- A world written out as the list of all it declares: whether it is settled is computed. -/
import rules_taken
namespace Language.Kernel

/-- All that a world declares, each with its block where it is a type's; and the counts, the int's cases, the truths and the maker of a quotient's values it knows. -/
structure Written where
  added : List (Int × Entry)
  counting : Option Counting
  signs : Option (Term × Term)
  truths : Option (Term × Term)
  made : Option Int := none
namespace Written
variable (written : Written)
def find (id : Int) : Option Entry := (written.added.find? (·.1 = id)).map (·.2)
/-- The world that declares just these. -/
def world : World := { World.empty with declared := fun id => (written.find id).map (·.1), block := fun id => (written.find id).bind (·.2), counting := written.counting, signs := written.signs, truths := written.truths, made := written.made }
/-- It names what is declared alone, at as many levels, and no binder further out than so many; there are no literals in it. -/
def Fits : Nat → Term → Prop
  | depth, .bound index => index < depth
  | _, .constant id levels => ((written.find id).map (·.1.levels.length)) = some levels.length
  | depth, .apply a b => Fits depth a ∧ Fits depth b
  | depth, .lambda a b | depth, .pi a b => Fits depth a ∧ Fits (depth + 1) b
  | _, .sort _ => True
  | _, _ => False
instance decide_fits : ∀ depth term, Decidable (written.Fits depth term)
  | depth, .bound index => inferInstanceAs (Decidable (index < depth))
  | _, .constant id levels => inferInstanceAs (Decidable (((written.find id).map (·.1.levels.length)) = some levels.length))
  | depth, .apply a b => @instDecidableAnd _ _ (decide_fits depth a) (decide_fits depth b)
  | depth, .lambda a b | depth, .pi a b => @instDecidableAnd _ _ (decide_fits depth a) (decide_fits (depth + 1) b)
  | _, .sort _ => .isTrue trivial
  | _, .free _ | _, .letIn _ _ _ | _, .projection _ _ _ | _, .numeral _ | _, .large _ | _, .quoted _ => .isFalse id
/-- Something is so of what is there, and something is there. -/
def Some {α : Type} (what : Option α) (good : α → Prop) : Prop := match what with | none => False | some one => good one
instance {α : Type} {what : Option α} {good : α → Prop} [∀ one, Decidable (good one)] : Decidable (Some what good) := match what with | none => .isFalse id | some one => inferInstanceAs (Decidable (good one))
theorem some_of {α : Type} {what : Option α} {good : α → Prop} (is : Some what good) : ∃ one, what = some one ∧ good one := by cases what with | none => exact is.elim | some one => exact ⟨one, rfl, is⟩
/-- It is declared at as many levels as this one. -/
def Alike (one other : Int) : Prop := Some (written.find one) fun a => Some (written.find other) fun b => a.1.levels.length = b.1.levels.length
/-- What this one computes by speaks of what is declared, and of its type's cases as they are. -/
def Computes (id : Int) : Kind → Prop
  | .postulate | .quotient _ | .opaque => True
  | .value value => written.Fits 0 value
  | .case of fields => Some (written.world.block of) fun block => ∀ single ∈ block.single of, single.case = id ∧ single.fields = fields
  | .recursor facts => (∀ rule ∈ facts.rules, written.Fits 0 rule) ∧ (∀ case ∈ facts.cases, case ≠ 0 ∧ written.Alike case facts.of) ∧ (written.find facts.of).isSome ∧
      Some (written.world.block facts.of) fun block => ∀ single ∈ block.single facts.of, facts.cases = [single.case] ∧ facts.fields = [single.fields] ∧ facts.indices = 0
  | _ => False
instance {id : Int} {kind : Kind} : Decidable (written.Computes id kind) := by unfold Computes Alike; cases kind <;> infer_instance
/-- Its block has a type of this id, whose cases are declared; and where it is no more than its fields, it is of one case. -/
def Blocks (id : Int) (block : Block) : Prop := (∃ family ∈ block.families, family.id = id) ∧ (∀ family ∈ block.families, family.id = id → ∀ case ∈ family.cases, written.Alike case.id id) ∧
  (∀ single ∈ block.single id, written.Fits 0 single.type ∧ ((written.find id).map (·.1.levels.length)) = some single.levels.length) ∧
  (block.plain = true → block.families.length = 1 ∧ ∀ family ∈ block.families, family.indices = 0 ∧ family.cases.length = 1)
instance {id : Int} {block : Block} : Decidable (written.Blocks id block) := by unfold Blocks Alike; infer_instance
/-- All of it is so. -/
def Sound : Prop := (written.added.map (·.1)).Nodup ∧ (∀ one ∈ written.added, one.1 ≠ 0 ∧ written.Fits 0 one.2.1.type ∧ written.Computes one.1 one.2.1.kind ∧ ∀ block ∈ one.2.2, written.Blocks one.1 block) ∧
  (∀ counting ∈ written.counting, (∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], written.Fits 0 term) ∧ ∀ term ∈ [counting.zero, counting.successor], match term with | .constant id [] => id ≠ 0 | _ => False) ∧
  (∀ both ∈ written.signs, written.Fits 0 both.1 ∧ written.Fits 0 both.2) ∧ ∀ both ∈ written.truths, written.Fits 0 both.1 ∧ written.Fits 0 both.2
instance : Decidable written.Sound := by
  have (term : Term) : Decidable (match term with | .constant id [] => id ≠ 0 | _ => False) := by split <;> infer_instance
  unfold Sound; infer_instance
variable {written}
theorem found_among {id : Int} {entry : Entry} (is : written.find id = some entry) : (id, entry) ∈ written.added := by
  obtain ⟨⟨other, held⟩, found, same⟩ := Option.map_eq_some_iff.mp is
  have here : other = id := by simpa using List.find?_some found
  have there := List.mem_of_find?_eq_some found
  rw [here, show held = entry from same] at there; exact there
theorem find_declared {id : Int} {declared : Declared} (is : written.world.declared id = some declared) : ∃ entry, (id, entry) ∈ written.added ∧ entry.1 = declared := by
  obtain ⟨entry, there, same⟩ := Option.map_eq_some_iff.mp is
  exact ⟨entry, found_among there, same⟩
theorem find_block {id : Int} {block : Block} (is : written.world.block id = some block) : ∃ entry, (id, entry) ∈ written.added ∧ entry.2 = some block := by
  obtain ⟨entry, is, same⟩ := Option.bind_eq_some_iff.mp is
  exact ⟨entry, found_among is, same⟩
/-- What is written there is what the world has. -/
theorem here (distinct : (written.added.map (·.1)).Nodup) {one : Int × Entry} (among : one ∈ written.added) : written.world.declared one.1 = some one.2.1 ∧ written.world.block one.1 = one.2.2 := by
  have found : written.find one.1 = some one.2 := by
    unfold find
    generalize written.added = added at distinct among
    induction added with
    | nil => cases among
    | cons first rest ih =>
      rw [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp among with rfl | among
      · simp
      · rw [List.find?_cons_of_neg (by simpa using fun same : first.1 = one.1 => distinct.1 (by rw [same]; exact List.mem_map_of_mem among))]; exact ih distinct.2 among
  exact ⟨by simp [world, found], by simp [world, found]⟩
theorem Fits.is {term : Term} : ∀ {depth : Nat}, written.Fits depth term → Fit written.world [] depth term ∧ ∀ part ∈ term.named, ∃ declared, written.world.declared part.1 = some declared := by
  induction term with
  | bound index => exact fun low => ⟨low, nofun⟩
  | sort => exact fun _ => ⟨trivial, nofun⟩
  | constant id levels =>
    intro _ is
    obtain ⟨entry, found, long⟩ := Option.map_eq_some_iff.mp is
    refine ⟨fun declared known => ?_, fun part among => ⟨entry.1, ?_⟩⟩
    · simp only [world, found, Option.map_some, Option.some.injEq] at known; subst known; exact long.symm
    · simp only [Term.named, List.mem_singleton] at among; subst among; simp [world, found]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh =>
    intro _ is
    exact ⟨⟨(ih is.1).1, (jh is.2).1⟩, fun part among => (List.mem_append.mp among).elim ((ih is.1).2 part) ((jh is.2).2 part)⟩
  | _ => exact fun is => is.elim
theorem Alike.is {one other : Int} (alike : written.Alike one other) : ∃ a b, written.world.declared one = some a ∧ written.world.declared other = some b ∧ a.levels.length = b.levels.length := by
  obtain ⟨a, here, is⟩ := some_of alike
  obtain ⟨b, there, same⟩ := some_of is
  exact ⟨a.1, b.1, by simp [world, here], by simp [world, there], same⟩
theorem single_of {id : Int} {single : Single} {block : Block} (blocked : written.world.block id = some block) (is : written.world.single id = some single) : single ∈ block.single id := by
  rw [World.single, blocked] at is; exact is
/-- Such a world is settled. -/
theorem settled (sound : written.Sound) : written.world.Settled := by
  obtain ⟨_, each, counts, signs, truths⟩ := sound
  have known {id : Int} {declared : Declared} (is : written.world.declared id = some declared) : id ≠ 0 ∧ written.Fits 0 declared.type ∧ written.Computes id declared.kind := by
    obtain ⟨_, among, rfl⟩ := find_declared is
    exact ⟨(each _ among).1, (each _ among).2.1, (each _ among).2.2.1⟩
  have blocked {id : Int} {block : Block} (is : written.world.block id = some block) : written.Blocks id block := by
    obtain ⟨_, among, same⟩ := find_block is
    exact (each _ among).2.2.2 block same
  have recursor {id : Int} {declared : Declared} {facts : Recursor} (is : written.world.declared id = some declared) (kind : declared.kind = .recursor facts) := kind ▸ (known is).2.2
  have value {id : Int} {declared : Declared} {value : Term} (is : written.world.declared id = some declared) (kind : declared.kind = .value value) : written.Fits 0 value := by
    have := (known is).2.2; rw [kind] at this; exact this
  have cased {id : Int} {declared : Declared} {of : Int} {fields : Nat} (is : written.world.declared id = some declared) (kind : declared.kind = .case of fields) : Some (written.world.block of) fun block => ∀ single ∈ block.single of, single.case = id ∧ single.fields = fields := by
    have := (known is).2.2; rw [kind] at this; exact this
  have single {id : Int} {single : Single} (is : written.world.single id = some single) : written.Fits 0 single.type ∧ ((written.find id).map (·.1.levels.length)) = some single.levels.length := by
    obtain ⟨_, there, is⟩ := Option.bind_eq_some_iff.mp is
    exact (blocked there).2.2.1 single is
  exact {
    whole := {
      unnamed := by
        cases is : written.world.declared 0 with
        | none => rfl
        | some _ => exact absurd rfl (known is).1
      types := fun _ _ is => (known is).2.1.is.1
      values := fun _ _ _ is kind => (value is kind).is.1
      rules := fun _ _ _ is kind rule among => ((recursor is kind).1 rule among).is.1
      cases := fun _ _ _ is kind => by
        obtain ⟨_, cases_, some_, _⟩ := recursor is kind
        obtain ⟨owner, found⟩ := Option.isSome_iff_exists.mp some_
        refine ⟨owner.1, by simp [world, found], fun case among => ⟨(cases_ case among).1, fun made there => ?_⟩⟩
        obtain ⟨a, b, here, there', same⟩ := (cases_ case among).2.is
        cases here.symm.trans there
        have : b = owner.1 := by simpa [world, found] using there'.symm
        exact this ▸ same
      singles := fun _ _ _ _ is kind single => by
        obtain ⟨_, there, each⟩ := some_of (recursor is kind).2.2.2
        exact each _ (single_of there single)
      made := fun _ _ _ _ _ is kind single => by
        obtain ⟨_, there, each⟩ := some_of (cased is kind)
        exact each _ (single_of there single)
      plain := fun _ block is plain => by
        obtain ⟨one, each⟩ := (blocked is).2.2.2 plain
        obtain ⟨family, same⟩ := List.length_eq_one_iff.mp one
        obtain ⟨bare, one⟩ := each family (by rw [same]; exact List.mem_singleton_self _)
        obtain ⟨case, same'⟩ := List.length_eq_one_iff.mp one
        exact ⟨family, case, same, bare, same'⟩
      truths := fun yes no is => ⟨(truths _ is).1.is.1, (truths _ is).2.is.1⟩
      counting := fun counting is term among => ((counts counting is).1 term among).is.1
      signs := fun natural negative is => ⟨(signs _ is).1.is.1, (signs _ is).2.is.1⟩
      structures := fun _ _ is => by
        obtain ⟨fits, long⟩ := single is
        obtain ⟨entry, found, long⟩ := Option.map_eq_some_iff.mp long
        exact ⟨fits.is.1, entry.1, by simp [world, found], long⟩
      literals := nofun
      bare := fun counting is term among => by
        have fits := (counts counting is).1 term (by simp only [List.mem_cons, List.not_mem_nil, or_false] at among ⊢; exact among.elim (fun is => .inr (.inl is)) fun is => .inr (.inr (.inl is)))
        have shape := (counts counting is).2 term among
        split at shape
        · next id =>
          obtain ⟨entry, found, long⟩ := Option.map_eq_some_iff.mp fits
          exact ⟨id, entry.1, rfl, shape, by simp [world, found], List.length_eq_zero_iff.mp long⟩
        · exact shape.elim
      families := fun _ _ family case is among same inside => by
        obtain ⟨a, b, here, there, long⟩ := ((blocked is).2.1 family among same case inside).is
        exact ⟨b, a, there, here, long⟩ }
    types := fun _ _ is => (known is).2.1.is.2
    values := fun _ _ _ is kind => (value is kind).is.2
    rules := fun _ _ _ is kind => ⟨fun rule among part inside => .inr (.inr (((recursor is kind).1 rule among).is.2 part inside)), fun case among => let ⟨a, _, here, _⟩ := ((recursor is kind).2.1 case among).2.is; ⟨a, here⟩⟩
    truths := fun yes no is => ⟨(truths _ is).1.is.2, (truths _ is).2.is.2⟩
    counting := fun counting is term among => ((counts counting is).1 term among).is.2
    signs := fun natural negative is => ⟨(signs _ is).1.is.2, (signs _ is).2.is.2⟩
    structures := fun _ _ is => (single is).1.is.2
    literals := nofun
    owned := fun _ _ is => (blocked is).1
    owners := fun _ _ is => ⟨fun _ kind => let ⟨block, there, _⟩ := some_of (recursor is kind).2.2.2; ⟨block, there⟩, fun _ _ kind => let ⟨block, there, _⟩ := some_of (cased is kind); ⟨block, there⟩⟩ }
end Written
end Language.Kernel
