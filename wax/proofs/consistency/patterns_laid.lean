/- Types whose fields name types declared before: MetaLean's environment grows by one after the other, and what each says is read by the words of those before it. -/
import patterns_name
import mapped
import steady
import linked
import narrower
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {within : ζ ≤ ζ'}
/-! ### What such a type says, in a larger environment and at other levels -/

variable {M : Meanings ζ} {M' : Meanings ζ'} {among : Int → Prop} {pattern : Pattern}
theorem Pattern.text_same (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike within M' among) : (pattern.text M).Same within (pattern.text M') where
  params := by
    refine (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => ?_))
    exact (Term.meant_map alike (names.params place place.isLt)).trans (Term.meant_congr (by simp [(said.params place place.isLt).2.1]) fun index _ => congrFun deeper_map index)
  field := fun case place => by
    refine (Term.meant_map alike (names.fields _ (List.getElem_mem case.isLt) place place.isLt)).trans (Term.meant_congr (by simp [(said.fields _ (List.getElem_mem case.isLt) place place.isLt).2.1]) fun index _ => ?_)
    exact (congrFun deeper_map index).trans (congrArg (fun bound => Links.deeper bound place index) deeper_map)
theorem Branching.Text.Same.block {t : Branching} {text : t.Text ζ} {text' : t.Text ζ'} (same : text.Same within text') (ranks : text.rank = text'.rank) : text.block.map within = text'.block := by
  simp only [Branching.Text.block, Inductive.map, Ctor.map, Field.map]
  rw [same.params, ranks]
  congr 1
  · exact Chain.none_is
  · funext _ case; congr 1
    · funext place; exact congrArg (Metalean.Field.mk · _) (same.field case place)
    · funext _; exact congrArg PosField.leaf Chain.none_is
    · exact Chain.none_is
theorem Pattern.reading_map (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike within M' among) {η : Head ζ (.inductive pattern.template.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (pattern.reading M η id levels).map within = pattern.reading M' (η.map within) id levels := by
  have same := Pattern.text_same said names alike
  unfold Pattern.reading; repeat' split
  all_goals first | exact untyped_map _ | exact Branching.type_word_map same | exact Branching.recursor_map same | exact Branching.case_word_map same
/-- Read by words that are alike it says the same. -/
theorem Pattern.text_alike {M' : Meanings ζ} (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike le_rfl M' among) : pattern.text M = pattern.text M' := by
  have same := Pattern.text_same said names alike
  have params := same.params; have fields := same.field
  rw [Ctx.map_refl] at params
  have fields : (pattern.text M).field = (pattern.text M').field := funext fun case => funext fun place => by have := fields case place; simpa using this
  change Branching.Text.mk _ _ _ = Branching.Text.mk _ _ _
  exact congrArg₂ (fun params field => Branching.Text.mk params field _) params fields
theorem Pattern.reading_instL {η : Head ζ (.inductive pattern.template.sig)} {id : Int} {ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ') {levels : List (Metalean.Level ℓ)} : (pattern.reading M η id levels){put_} = pattern.reading M η id (levels.map (·{put_})) := by
  have inner : (pattern.inner_levels levels).map (·{put_}) = pattern.inner_levels (levels.map (·{put_})) := by
    simp only [Pattern.inner_levels, List.map_map]; exact List.map_congr_left fun name _ => congrFun (named_instL put_) name
  have into_ : (pattern.inner_into levels){put_} = pattern.inner_into (levels.map (·{put_})) := (Level.meant_given).trans (congrArg (Level.meant · _) (named_instL put_))
  unfold Pattern.reading
  simp only [List.length_map]
  repeat' split
  · exact (Branching.type_word_instL put_).trans (congrArg _ (levels_instL put_))
  · exact untyped_instL put_
  · rw [Branching.recursor_instL, levels_instL, inner, into_]
  · exact untyped_instL put_
  · exact (Branching.case_word_instL put_).trans (congrArg (fun levels => Branching.case_word _ _ levels _) (levels_instL put_))
  · exact untyped_instL put_
  · exact untyped_instL put_

/-! ### Words with one type more, and with as many as there are -/

/-- A field that is taken of its values: it has one case, with this field, and holds nothing above it. -/
def Pattern.Taken (pattern : Pattern) (field : Int) : Prop := pattern.above = false ∧ ∃ shape, pattern.cases = [shape] ∧ 0 < field ∧ field ≤ shape.fields
open Classical in
/-- These words, and those of one type more. -/
noncomputable def Meanings.adding (M : Meanings ζ) (pattern : Pattern) (η : Head ζ (.inductive pattern.template.sig)) : Meanings ζ where
  constant id _ levels := if id ∈ pattern.ids then pattern.reading M η id levels else M.constant id levels
  number count _ := M.number count
  text value _ := M.text value
  projection id field _ _ e := if id = pattern.type then if pattern.Taken field then .proj (field - 1).toNat e else untyped else M.projection id field e
  projection_subst := by intros; split <;> (try split) <;> simp [untyped, Expr.subst, M.projection_subst]
/-- The environment declares each of these types, the last first, as it is said by the words of those before it; and these are the words of all, over some to start with. -/
inductive Formed (E : Env ζ) (base : Meanings ζ) : List Pattern → Meanings ζ → Prop
  | none : Formed E base [] base
  | more {pattern : Pattern} {older : List Pattern} {M : Meanings ζ} (η : Head ζ (.inductive pattern.template.sig)) : Formed E base older M → (E.get η).block = (pattern.text M).block → Formed E base (pattern :: older) (M.adding pattern η)
variable {E : Env ζ} {base : Meanings ζ} {world : World} {chains : List Links} {patterns : List Pattern} {equalities : List Equating}
theorem Meanings.adding_apart {η : Head ζ (.inductive pattern.template.sig)} {id : Int} (apart : id ∉ pattern.ids) : (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), (M.adding pattern η).constant id levels = M.constant id levels) ∧ ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), (M.adding pattern η).projection id field e = M.projection id field e :=
  ⟨fun _ => ite_eq_right apart, fun _ {_ _} _ => ite_eq_right fun same : id = pattern.type => apart (same.symm ▸ Pattern.type_among)⟩
/-- What was named before is read as before. -/
theorem Meanings.adding_alike {η : Head ζ (.inductive pattern.template.sig)} (apart : ∀ id, among id → id ∉ pattern.ids) : M.Alike le_rfl (M.adding pattern η) among where
  constant := fun id is _ _ => (Expr.map_refl _).trans ((adding_apart (apart id is)).1 _).symm
  number := fun _ {_} => by simp [Meanings.adding]
  text := fun _ {_} => by simp [Meanings.adding]
  projection := fun id is field {_ _} e => (Expr.map_refl _).trans ((adding_apart (M := M) (η := η) (apart id is)).2 field e).symm |>.trans (by rw [Expr.map_refl])
theorem Formed.literals (formed : Formed E base patterns M) : (∀ count {ℓ : Nat}, (M.number count : Expr ζ ℓ 0) = base.number count) ∧ ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0) = base.text value := by
  induction formed with
  | none => exact ⟨fun _ {_} => rfl, fun _ {_} => rfl⟩
  | more _ _ _ ih => exact ih
/-- What is of none of these types is read as at the start. -/
theorem Formed.apart (formed : Formed E base patterns M) {id : Int} (apart : ∀ pattern ∈ patterns, id ∉ pattern.ids) : (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = base.constant id levels) ∧ ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = base.projection id field e := by
  induction formed with
  | none => exact ⟨fun _ => rfl, fun _ {_ _} _ => rfl⟩
  | more _ _ _ ih =>
    have before := ih fun pattern among => apart pattern (List.mem_cons_of_mem _ among)
    have here := Meanings.adding_apart (M := ‹_›) (η := ‹_›) (apart _ List.mem_cons_self)
    exact ⟨fun levels => (here.1 levels).trans (before.1 levels), fun field {_ _} e => (here.2 field e).trans (before.2 field e)⟩
/-- A field of what is no type of these is read as at the start. -/
theorem Formed.only (formed : Formed E base patterns M) (id : Int) (apart : ∀ pattern ∈ patterns, id ≠ pattern.type) (untyped_ : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), base.projection id field e = untyped) : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := by
  induction formed with
  | none => exact untyped_
  | more _ _ _ ih => exact fun field {_ _} e => (ite_eq_right (apart _ List.mem_cons_self)).trans (ih (fun pattern among => apart pattern (List.mem_cons_of_mem _ among)) field e)
open Classical in
/-- Where each of them is declared, and how its words are read there. -/
structure Forms (E : Env ζ) (M : Meanings ζ) (pattern : Pattern) (η : Head ζ (.inductive pattern.template.sig)) : Prop where
  at_ : (E.get η).block = (pattern.text M).block
  constant : ∀ id ∈ pattern.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = pattern.reading M η id levels
  projection : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection pattern.type field e = if pattern.Taken field then .proj (field - 1).toNat e else untyped
/-- Words that are alike for all it says and for its own constants read it alike. -/
theorem Forms.alike {M' : Meanings ζ} {η : Head ζ (.inductive pattern.template.sig)} (forms : Forms E M pattern η) (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike le_rfl M' among) (own : M.Alike le_rfl M' (· ∈ pattern.ids)) : Forms E M' pattern η := by
  have same := Pattern.text_alike said names alike
  have reading : ∀ {id : Int} {ℓ : Nat} {levels : List (Metalean.Level ℓ)}, pattern.reading M η id levels = pattern.reading M' η id levels := by intros; unfold Pattern.reading; rw [same]
  exact {
    at_ := by rw [← same]; exact forms.at_
    constant := fun id inside _ levels => by have := own.constant id inside levels; simp only [Expr.map_refl] at this; rw [← this, ← reading]; exact forms.constant id inside levels
    projection := fun field {_ _} e => by have := own.projection pattern.type Pattern.type_among field e; simp only [Expr.map_refl] at this; rw [← this]; exact forms.projection field e }
theorem Fits.names_ground {older : List Pattern} (fits : pattern.Fits (world.only (world.ground chains older equalities))) : pattern.Names (world.ground chains older equalities) :=
  have known : ∀ {id}, (world.only (world.ground chains older equalities)).declared id ≠ none → world.ground chains older equalities id := fun is => let ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is; (World.only_declared.mp is).1
  ⟨fun place low id is => known (fits.names.params place low id is), fun shape among place low id is => known (fits.names.fields shape among place low id is)⟩
theorem Formed.each (formed : Formed E base patterns M) : world.Laid chains equalities patterns → ∀ pattern ∈ patterns, ∃ η, Forms E M pattern η := by
  induction formed with
  | none => exact fun _ => nofun
  | @more first older M η before at_ ih =>
    intro laid pattern among
    cases laid with
    | more laid right declared some_ apart fits =>
      have alike : M.Alike le_rfl (M.adding first η) (world.ground chains older equalities) := Meanings.adding_alike fun id is inside => apart id inside is
      rcases List.mem_cons.mp among with rfl | among
      · have same := Pattern.text_alike right.said (Fits.names_ground fits) alike
        have reading : ∀ {id : Int} {ℓ : Nat} {levels : List (Metalean.Level ℓ)}, pattern.reading M η id levels = pattern.reading (M.adding pattern η) η id levels := by intros; unfold Pattern.reading; rw [same]
        exact ⟨η, same ▸ at_, fun id inside _ levels => (ite_eq_left inside).trans reading, fun field {_ _} e => ite_eq_left rfl⟩
      · obtain ⟨η', forms⟩ := ih laid pattern among
        obtain ⟨right', _, _, _, _, less, _, fits'⟩ := laid.each pattern among
        refine ⟨η', forms.alike right'.said (among := world.ground chains older equalities) ⟨fun place low id is => less id ((Fits.names_ground fits').params place low id is), fun shape among place low id is => less id ((Fits.names_ground fits').fields shape among place low id is)⟩ alike ?_⟩
        exact Meanings.adding_alike fun id inside own => apart id own (.inl (.inr (.inl ⟨_, among, inside⟩)))
/-- The words of all keep under other levels where those they start with do. -/
theorem Formed.steady (formed : Formed E base patterns M) (steady : base.Steady (world.ground chains [] equalities)) : M.Steady (world.ground chains patterns equalities) := by
  induction formed with
  | none => exact steady
  | @more first older M η _ _ ih => exact {
      constant := fun id is _ _ levels put_ => by
        simp only [Meanings.adding]
        split
        · exact Pattern.reading_instL put_
        · next apart => exact ih.constant id ((World.ground_more.mp is).resolve_left apart) levels put_
      number := ih.number
      text := ih.text
      projection := fun id field _ _ _ put_ e => by
        simp only [Meanings.adding]
        split
        · split
          · rfl
          · exact untyped_instL put_
        · exact ih.projection id field put_ e }
/-- In a larger environment the same types are declared, and the words of all are the same. -/
theorem Formed.moved {E' : Env ζ'} {base' : Meanings ζ'} (pre : Env.Prefix E E') (alike : base.Alike pre.sigs base' fun _ => True) (formed : Formed E base patterns M) : (∀ pattern ∈ patterns, pattern.Says) → ∃ M', Formed E' base' patterns M' ∧ M.Alike pre.sigs M' fun _ => True := by
  induction formed with
  | none => exact fun _ => ⟨_, .none, alike⟩
  | @more first older M η _ at_ ih =>
    intro said
    obtain ⟨M', formed, alike⟩ := ih fun pattern among => said pattern (List.mem_cons_of_mem _ among)
    have here := said first List.mem_cons_self
    have names : first.Names fun _ => True := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
    refine ⟨_, .more (η.map pre.sigs) formed ?_, ?_⟩
    · rw [Env.get_map pre, Entry.block_map, at_]; exact (Pattern.text_same here names alike).block rfl
    · exact {
        constant := fun id _ _ levels => by
          simp only [Meanings.adding]
          split
          · exact Pattern.reading_map here names alike
          · exact alike.constant id trivial levels
        number := alike.number
        text := alike.text
        projection := fun id _ field {_ _} e => by
          simp only [Meanings.adding]
          split
          · split
            · rfl
            · exact untyped_map _
          · exact alike.projection id trivial field e }
end Language.Kernel
