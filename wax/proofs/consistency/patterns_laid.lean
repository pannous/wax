/- Types whose fields name what is declared before, types, definitions and laws: MetaLean's environment grows by the types one after the other, and what each says is read by the words of what stands before it, a definition or a law as its value. -/
import patterns_name
import openings
import linked
import narrower
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {within : ζ ≤ ζ'}
/-! ### What such a type says, in a larger environment and at other levels -/

variable {M : Meanings ζ} {M' : Meanings ζ'} {among : Int → Prop} {pattern : Pattern}
/-- Whatever it names is something. -/
theorem Pattern.Names.anything : pattern.Names fun _ => True := ⟨by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial⟩
theorem Pattern.told_same {count : Nat} {t : Term} (bare : t.frees = []) (names : ∀ id, t.uses id → among id) (alike : M.Alike within M' among) : (pattern.told M count t).map within = pattern.told M' count t :=
  (Term.meant_map alike names).trans (Term.meant_congr (by simp [bare]) fun index _ => (congrFun deeper_map index).trans (congrArg (fun bound => Links.deeper bound count index) deeper_map))
theorem Pattern.told_in_same {count more : Nat} {t : Term} (bare : t.frees = []) (names : ∀ id, t.uses id → among id) (alike : M.Alike within M' among) : (pattern.told_in M count more t).map within = pattern.told_in M' count more t :=
  (Term.meant_map alike names).trans (Term.meant_congr (by simp [bare]) fun index _ => (congrFun deeper_map index).trans (congrArg (fun bound => Links.deeper bound more index) (deeper_map.trans (congrArg (fun bound => Links.deeper bound count) deeper_map))))
theorem Pattern.text_same (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike within M' among) : (pattern.text M).Same within (pattern.text M') where
  params := by
    refine (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => ?_))
    exact (Term.meant_map alike (names.params place place.isLt)).trans (Term.meant_congr (by simp [(said.params place place.isLt).2.1]) fun index _ => congrFun deeper_map index)
  indices := fun s => (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => told_same (said.indices _ (kin_among s) place place.isLt).2.1 (names.indices _ (kin_among s) place place.isLt) alike))
  field := fun case place => told_same (said.fields _ (kin_among case.1) _ (shape_among case) place place.isLt).2.1 (names.fields _ (kin_among case.1) _ (shape_among case) place place.isLt) alike
  arm := fun case own place => told_in_same (said.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt).2.1 (names.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt) alike
  aim := fun case own i => by
    have low := i.isLt
    simp only [of_is said] at low
    exact told_in_same (said.aims _ (kin_among case.1) _ (shape_among case) own own.isLt i low).2.1 (names.aims _ (kin_among case.1) _ (shape_among case) own own.isLt i low) alike
  target := fun case i => told_same (said.targets _ (kin_among case.1) _ (shape_among case) i i.isLt).2.1 (names.targets _ (kin_among case.1) _ (shape_among case) i i.isLt) alike
/-- In one environment it is then the same. -/
theorem Branching.Text.Same.alike {t : Branching} {text text' : t.Text ζ} (same : text.Same le_rfl text') (ranks : text.rank = text'.rank) (arm_ranks : text.arm_rank = text'.arm_rank) : text = text' := by
  obtain ⟨params, indices, field, arm, aim, target⟩ := same
  obtain ⟨_, _, _, _, _, _, _, _⟩ := text; obtain ⟨_, _, _, _, _, _, _, _⟩ := text'
  simp only [Ctx.map_refl, Expr.map_refl] at params indices field arm aim target
  cases ranks; cases arm_ranks; cases params; cases (funext indices : _ = _)
  cases (funext fun case => funext (field case) : _ = _)
  cases (funext fun case => funext fun own => funext (arm case own) : _ = _)
  cases (funext fun case => funext fun own => funext (aim case own) : _ = _)
  cases (funext fun case => funext (target case) : _ = _)
  rfl
theorem Branching.Text.Same.is {t : Branching} {text : t.Text ζ} {text' : t.Text ζ'} (same : text.Same within text') (ranks : text.rank = text'.rank) (arm_ranks : text.arm_rank = text'.arm_rank) : text.map within = text' :=
  (show (text.map within).Same le_rfl text' from ⟨(Ctx.map_refl _).trans same.params, fun s => (Ctx.map_refl _).trans (same.indices s), fun case place => (Expr.map_refl _).trans (same.field case place), fun case own place => (Expr.map_refl _).trans (same.arm case own place), fun case own i => (Expr.map_refl _).trans (same.aim case own i), fun case i => (Expr.map_refl _).trans (same.target case i)⟩).alike ranks arm_ranks
theorem Pattern.reading_map (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike within M' among) {η : Branching.Realised pattern.template ζ} {id : Int} {levels : List (Metalean.Level ℓ)} : (pattern.reading M η id levels).map within = pattern.reading M' (η.map within) id levels := by
  have same := Pattern.text_same said names alike
  unfold Pattern.reading; repeat' split
  all_goals first | exact untyped_map _ | exact Branching.type_word_map same | exact Branching.recursor_map same | exact Branching.case_word_map same
/-- Read by words that are alike it says the same. -/
theorem Pattern.text_alike {M' : Meanings ζ} (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike le_rfl M' among) : pattern.text M = pattern.text M' := (Pattern.text_same said names alike).alike rfl rfl
theorem Pattern.reading_instL {η : Branching.Realised pattern.template ζ} {id : Int} {ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ') {levels : List (Metalean.Level ℓ)} : (pattern.reading M η id levels){put_} = pattern.reading M η id (levels.map (·{put_})) := by
  have inner : (pattern.inner_levels levels).map (·{put_}) = pattern.inner_levels (levels.map (·{put_})) := by
    simp only [Pattern.inner_levels, List.map_map]; exact List.map_congr_left fun name _ => congrFun (named_instL put_) name
  have into_ : (pattern.inner_into levels){put_} = pattern.inner_into (levels.map (·{put_})) := (Level.meant_given).trans (congrArg (Level.meant · _) (named_instL put_))
  unfold Pattern.reading
  simp only [List.length_map]
  repeat' split
  · exact (Branching.type_word_instL put_).trans (congrArg (fun levels => Branching.type_word _ _ levels _) (levels_instL put_))
  · exact untyped_instL put_
  · rw [Branching.recursor_instL, levels_instL, inner, into_]
  · exact untyped_instL put_
  · exact (Branching.case_word_instL put_).trans (congrArg (fun levels => Branching.case_word _ _ levels _) (levels_instL put_))
  · exact untyped_instL put_
  · exact untyped_instL put_

/-! ### Words with one type more, and with as many as there are -/

/-- What is taken of the values of this one of the types: it has one case, which holds so many, and no index, and holds nothing above it. -/
def Pattern.Taken (pattern : Pattern) (id field : Int) : Prop := pattern.above = false ∧ ∃ kin ∈ pattern.kinds, kin.type = id ∧ kin.indices = 0 ∧ ∃ shape, kin.cases = [shape] ∧ 0 < field ∧ field ≤ shape.size
open Classical in
/-- These words, and those of one type more. -/
noncomputable def Meanings.adding (M : Meanings ζ) (pattern : Pattern) (η : Branching.Realised pattern.template ζ) : Meanings ζ where
  constant id _ levels := if id ∈ pattern.ids then pattern.reading M η id levels else M.constant id levels
  number count _ := M.number count
  text value _ := M.text value
  projection id field _ _ e := if id ∈ pattern.types then if pattern.Taken id field then .proj (field - 1).toNat e else untyped else M.projection id field e
  projection_subst := by intros; split <;> (try split) <;> simp [untyped, Expr.subst, M.projection_subst]
/-- What a value is read as, by these words, given so many levels as it is declared at. -/
def Valued.reading (one : Valued) (M : Meanings ζ) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if levels.length = one.declared.levels.length then one.value.means M (by_name one.declared.levels levels) fun _ => .prop else untyped
/-- These words, and one value more. -/
def Meanings.valuing (M : Meanings ζ) (one : Valued) : Meanings ζ := M.but fun id {_} levels => if id = one.id then one.reading M levels else M.constant id levels
/-- MetaLean numbers what is taken of a value as wax does, whichever parameters are opened, where the values of the block's types come last. -/
theorem Pattern.itself_numbered {text : pattern.template.Text ζ} {said : pattern.template.Text ζ'} {η : Head ζ' (.inductive text.opening.sig)} : pattern.Numbered (Branching.itself text.opening said η) := fun case single first =>
  Branching.places (t := pattern.template) (case := case) (motive := fun place => Branching.taken_at text.opening case place = place.val)
    (fun field => (Branching.Text.opening_numbers single field).trans (Shape.first_at first field).symm)
    fun own => by
      rw [Branching.taken_at, show (pattern.template.turn case) (Branching.at_own own) = .inr own from (pattern.template.turn case).apply_symm_apply _]
      refine Eq.trans ?_ (Shape.own_last first own).symm
      have all : text.opening.keeps case + text.opening.gives case = pattern.template.fields case := by simpa using (Fintype.card_congr (text.opening.fields case)).symm
      exact (Nat.add_assoc ..).symm.trans (congrArg (· + own.val) all)
/-- The environment declares each of these types, the last first, as it is said by the words of those before it; and these are the words of all, over some to start with. -/
inductive Formed (E : Env ζ) (base : Meanings ζ) : List Layer → Meanings ζ → Prop
  | none : Formed E base [] base
  | more {pattern : Pattern} {older : List Layer} {M : Meanings ζ} (η : Branching.Realised pattern.template ζ) : Formed E base older M → η.Stays E (pattern.text M) → pattern.Numbered η → Formed E base (.types pattern :: older) (M.adding pattern η)
  | value {one : Valued} {older : List Layer} {M : Meanings ζ} : Formed E base older M → Formed E base (.value one :: older) (M.valuing one)
variable {E : Env ζ} {base : Meanings ζ} {world : World} {chains : List Links} {layers : List Layer} {equalities : List Equating}
theorem Meanings.adding_apart {η : Branching.Realised pattern.template ζ} {id : Int} (apart : id ∉ pattern.ids) : (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), (M.adding pattern η).constant id levels = M.constant id levels) ∧ ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), (M.adding pattern η).projection id field e = M.projection id field e :=
  ⟨fun _ => ite_eq_right apart, fun _ {_ _} _ => ite_eq_right fun is => apart (Pattern.types_among is)⟩
/-- What was named before is read as before. -/
theorem Meanings.adding_alike {η : Branching.Realised pattern.template ζ} (apart : ∀ id, among id → id ∉ pattern.ids) : M.Alike le_rfl (M.adding pattern η) among where
  constant := fun id is _ _ => (Expr.map_refl _).trans ((adding_apart (apart id is)).1 _).symm
  number := fun _ {_} => by simp [Meanings.adding]
  text := fun _ {_} => by simp [Meanings.adding]
  projection := fun id is field {_ _} e => (Expr.map_refl _).trans ((adding_apart (M := M) (η := η) (apart id is)).2 field e).symm |>.trans (by rw [Expr.map_refl])
theorem Meanings.valuing_apart {one : Valued} {id : Int} (apart : id ≠ one.id) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : (M.valuing one).constant id levels = M.constant id levels := ite_eq_right apart
theorem Meanings.valuing_alike {one : Valued} (apart : ∀ id, among id → id ≠ one.id) : M.Alike le_rfl (M.valuing one) among where
  constant := fun id is _ _ => (Expr.map_refl _).trans (valuing_apart (apart id is) _).symm
  number := fun _ {_} => Expr.map_refl _
  text := fun _ {_} => Expr.map_refl _
  projection := fun _ _ _ {_ _} _ => (Expr.map_refl _).trans (by rw [Expr.map_refl]; rfl)
theorem Formed.literals (formed : Formed E base layers M) : (∀ count {ℓ : Nat}, (M.number count : Expr ζ ℓ 0) = base.number count) ∧ ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0) = base.text value := by
  induction formed with
  | none => exact ⟨fun _ {_} => rfl, fun _ {_} => rfl⟩
  | more _ _ _ _ ih | value _ ih => exact ih
/-- What is of none of these types is read as at the start. -/
theorem Formed.apart (formed : Formed E base layers M) {id : Int} (apart : ∀ pattern ∈ layers, id ∉ pattern.ids) : (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = base.constant id levels) ∧ ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = base.projection id field e := by
  induction formed with
  | none => exact ⟨fun _ => rfl, fun _ {_ _} _ => rfl⟩
  | value _ ih =>
    have before := ih fun layer among => apart layer (List.mem_cons_of_mem _ among)
    exact ⟨fun levels => (Meanings.valuing_apart (fun same => apart _ List.mem_cons_self (List.mem_singleton.mpr same)) levels).trans (before.1 levels), before.2⟩
  | more _ _ _ _ ih =>
    have before := ih fun pattern among => apart pattern (List.mem_cons_of_mem _ among)
    have here := Meanings.adding_apart (M := ‹_›) (η := ‹_›) (apart _ List.mem_cons_self)
    exact ⟨fun levels => (here.1 levels).trans (before.1 levels), fun field {_ _} e => (here.2 field e).trans (before.2 field e)⟩
/-- A field of what is no type of these is read as at the start. -/
theorem Formed.only (formed : Formed E base layers M) (id : Int) (apart : ∀ pattern, .types pattern ∈ layers → id ∉ pattern.types) (untyped_ : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), base.projection id field e = untyped) : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := by
  induction formed with
  | none => exact untyped_
  | value _ ih => exact ih fun pattern among => apart pattern (List.mem_cons_of_mem _ among)
  | more _ _ _ _ ih => exact fun field {_ _} e => (ite_eq_right (apart _ List.mem_cons_self)).trans (ih (fun pattern among => apart pattern (List.mem_cons_of_mem _ among)) field e)
open Classical in
/-- Where each of them is declared, and how its words are read there. -/
structure Forms (E : Env ζ) (M : Meanings ζ) (pattern : Pattern) (η : Branching.Realised pattern.template ζ) : Prop where
  stays : η.Stays E (pattern.text M)
  numbered : pattern.Numbered η
  constant : ∀ id ∈ pattern.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = pattern.reading M η id levels
  projection : ∀ id ∈ pattern.types, ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = if pattern.Taken id field then .proj (field - 1).toNat e else untyped
/-- Words that are alike for all it says and for its own constants read it alike. -/
theorem Forms.alike {M' : Meanings ζ} {η : Branching.Realised pattern.template ζ} (forms : Forms E M pattern η) (said : pattern.Says) (names : pattern.Names among) (alike : M.Alike le_rfl M' among) (own : M.Alike le_rfl M' (· ∈ pattern.ids)) : Forms E M' pattern η := by
  have same := Pattern.text_alike said names alike
  have reading : ∀ {id : Int} {ℓ : Nat} {levels : List (Metalean.Level ℓ)}, pattern.reading M η id levels = pattern.reading M' η id levels := by intros; unfold Pattern.reading; rw [same]
  exact {
    stays := by rw [← same]; exact forms.stays
    numbered := forms.numbered
    constant := fun id inside _ levels => by have := own.constant id inside levels; simp only [Expr.map_refl] at this; rw [← this, ← reading]; exact forms.constant id inside levels
    projection := fun id is field {_ _} e => by have := own.projection id (Pattern.types_among is) field e; simp only [Expr.map_refl] at this; rw [← this]; exact forms.projection id is field e }
/-- What is said of a value where words are read: it is read as its value by the same words. -/
def Valued.Read (one : Valued) (M : Meanings ζ) : Prop := ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant one.id levels = one.reading M levels
theorem Valued.reading_map {M : Meanings ζ} {M' : Meanings ζ'} {one : Valued} (names : ∀ id, one.value.uses id → among id) (alike : M.Alike within M' among) {levels : List (Metalean.Level ℓ)} : (one.reading M levels).map within = one.reading M' levels := by
  unfold Valued.reading; split
  · exact Term.meant_map alike names
  · exact untyped_map _
theorem Valued.reading_alike {M' : Meanings ζ} {one : Valued} (names : ∀ id, one.value.uses id → among id) (alike : M.Alike le_rfl M' among) {levels : List (Metalean.Level ℓ)} : one.reading M levels = one.reading M' levels := (Expr.map_refl _).symm.trans (Valued.reading_map names alike)
/-- What a layer is where words are read: types a place of the environment declares, or a value read as such. -/
def Layer.Read (E : Env ζ) (M : Meanings ζ) : Layer → Prop
  | .types pattern => ∃ η, Forms E M pattern η
  | .value one => one.Read M
/-- What a layer says names nothing but what stands before it. -/
def Layer.Names (among : Int → Prop) : Layer → Prop
  | .types pattern => pattern.Says ∧ pattern.Names among
  | .value one => ∀ id, one.value.uses id → among id
theorem Layer.Names.wider {layer : Layer} {among more : Int → Prop} (names : layer.Names among) (within : ∀ id, among id → more id) : layer.Names more := by
  cases layer with
  | types => exact ⟨names.1, names.2.wider within⟩
  | value => exact fun id is => within id (names id is)
theorem Layer.Read.alike {M' : Meanings ζ} {layer : Layer} (read : layer.Read E M) (names : layer.Names among) (alike : M.Alike le_rfl M' among) (own : M.Alike le_rfl M' (· ∈ layer.ids)) : layer.Read E M' := by
  cases layer with
  | types => obtain ⟨η, forms⟩ := read; exact ⟨η, forms.alike names.1 names.2 alike own⟩
  | value one =>
    intro _ levels
    have here := own.constant one.id (List.mem_singleton_self _) levels
    rw [Expr.map_refl] at here
    rw [← here, ← Valued.reading_alike names alike]; exact read levels
theorem Layer.Fits.names {layer : Layer} {older : List Layer} (fits : layer.Fits world (world.only (world.ground chains older equalities))) : layer.Names (world.ground chains older equalities) := by
  have known : ∀ {id}, (world.only (world.ground chains older equalities)).declared id ≠ none → world.ground chains older equalities id := fun is => let ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is; (World.only_declared.mp is).1
  cases layer with
  | types => exact ⟨fits.1.said, fits.2.2.2.names.wider fun _ => known⟩
  | value => exact fun id is => known (Valued.Fits.names fits id ⟨_, by simp, is⟩)
theorem Formed.each (formed : Formed E base layers M) : world.Laid chains equalities layers → ∀ layer ∈ layers, layer.Read E M := by
  have next {first : Layer} {older : List Layer} {M M' : Meanings ζ} (laid : world.Laid chains equalities older) (alike : M.Alike le_rfl M' (world.ground chains older equalities)) (here : first.Read E M') (ih : ∀ layer ∈ older, layer.Read E M) : ∀ layer ∈ first :: older, layer.Read E M' := fun layer among => by
    rcases List.mem_cons.mp among with rfl | among
    · exact here
    · obtain ⟨_, _, less, _, fits⟩ := laid.each layer among
      refine (ih layer among).alike (among := world.ground chains older equalities) (fits.names.wider less) alike ?_
      exact ⟨fun id inside => alike.constant id (.inl (.inr (.inl ⟨_, among, inside⟩))), alike.number, alike.text, fun id inside => alike.projection id (.inl (.inr (.inl ⟨_, among, inside⟩)))⟩
  induction formed with
  | none => exact fun _ => nofun
  | @more pattern older M η before stays numbered ih =>
    intro laid
    cases laid with
    | more laid apart fits =>
      have alike : M.Alike le_rfl (M.adding pattern η) (world.ground chains older equalities) := Meanings.adding_alike fun id is inside => apart id inside is
      refine next laid alike ?_ (ih laid)
      have same := Pattern.text_alike (Layer.Fits.names fits).1 (Layer.Fits.names fits).2 alike
      have reading : ∀ {id : Int} {ℓ : Nat} {levels : List (Metalean.Level ℓ)}, pattern.reading M η id levels = pattern.reading (M.adding pattern η) η id levels := by intros; unfold Pattern.reading; rw [same]
      exact ⟨η, same ▸ stays, numbered, fun id inside _ levels => (ite_eq_left inside).trans reading, fun id is field {_ _} e => ite_eq_left is⟩
  | @value one older M before ih =>
    intro laid
    cases laid with
    | more laid apart fits =>
      have alike : M.Alike le_rfl (M.valuing one) (world.ground chains older equalities) := Meanings.valuing_alike fun id is same => apart id (List.mem_singleton.mpr same) is
      exact next laid alike (fun {_} levels => (ite_eq_left rfl).trans (Valued.reading_alike (Layer.Fits.names fits) alike)) (ih laid)
/-- The words of all keep under other levels where those they start with do. -/
theorem Formed.steady (formed : Formed E base layers M) (laid : world.Laid chains equalities layers) (steady : base.Steady (world.ground chains [] equalities)) : M.Steady (world.ground chains layers equalities) := by
  induction formed with
  | none => exact steady
  | @value one older M _ ih =>
    cases laid with
    | more laid _ fits =>
      have ih := ih laid
      exact {
        constant := fun id is _ _ levels put_ => by
          simp only [Meanings.valuing, Meanings.but]
          split
          · unfold Valued.reading
            rw [List.length_map]; split
            · exact (Term.meant_instL ih (Layer.Fits.names fits)).trans (by rw [named_instL]; rfl)
            · exact untyped_instL put_
          · next apart => exact ih.constant id ((World.ground_more.mp is).resolve_left fun same => apart (List.mem_singleton.mp same)) levels put_
        number := ih.number
        text := ih.text
        projection := ih.projection }
  | @more first older M η _ _ _ ih =>
    have ih := ih (by cases laid with | more laid => exact laid)
    exact {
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
theorem Formed.moved {E' : Env ζ'} {base' : Meanings ζ'} (pre : Env.Prefix E E') (alike : base.Alike pre.sigs base' fun _ => True) (formed : Formed E base layers M) : (∀ pattern, .types pattern ∈ layers → pattern.Says) → ∃ M', Formed E' base' layers M' ∧ M.Alike pre.sigs M' fun _ => True := by
  induction formed with
  | none => exact fun _ => ⟨_, .none, alike⟩
  | @value one older M _ ih =>
    intro said
    obtain ⟨M', formed, alike⟩ := ih fun pattern among => said pattern (List.mem_cons_of_mem _ among)
    exact ⟨_, .value formed, {
      constant := fun id _ _ levels => by
        simp only [Meanings.valuing, Meanings.but]
        split
        · exact Valued.reading_map (fun _ _ => trivial) alike
        · exact alike.constant id trivial levels
      number := alike.number
      text := alike.text
      projection := alike.projection }⟩
  | @more first older M η _ stays numbered ih =>
    intro said
    obtain ⟨M', formed, alike⟩ := ih fun pattern among => said pattern (List.mem_cons_of_mem _ among)
    have here := said first List.mem_cons_self
    have names : first.Names fun _ => True := .anything
    refine ⟨_, .more (η.map pre.sigs) formed ?_ numbered, ?_⟩
    · exact (Pattern.text_same here names alike).is rfl rfl ▸ stays.moved pre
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
