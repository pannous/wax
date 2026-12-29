/- Each word of a world stays the same word where the environment is larger, and at other levels; and an environment that declares all its types. -/
import mapped
import steady
import chained
import openings
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {within : ζ ≤ ζ'}
/-! ### All words of a world -/

variable {world : World} {chains : List Links} {layers : List Layer} {equalities : List Equating}
theorem Links.reading_map {links : Links} {η : Head ζ (.inductive links.chain.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (links.reading η id levels).map within = links.reading (η.map within) id levels := by
  unfold Links.reading; repeat' split
  all_goals first | exact untyped_map _ | exact Chain.kind_map _ | exact Chain.recursor_map _ | exact Chain.word_map _
theorem Equating.reading_map {equating : Equating} {η : Head ζ (.inductive Eq.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (equating.reading η id levels).map within = equating.reading (η.map within) id levels := by
  unfold Equating.reading; simp only [apply_ite (Expr.map within), untyped_map, Equals.type_word_map, Equals.case_word_map, Equals.recursor_word_map]
theorem Links.reading_instL {links : Links} {η : Head ζ (.inductive links.chain.sig)} {id : Int} {ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ') {levels : List (Metalean.Level ℓ)} : (links.reading η id levels){put_} = links.reading η id (levels.map (·{put_})) := by
  have inner : (links.inner_levels levels).map (·{put_}) = links.inner_levels (levels.map (·{put_})) := by
    simp only [Links.inner_levels, List.map_map]; exact List.map_congr_left fun name _ => congrFun (named_instL put_) name
  have into_ : (links.inner_into levels){put_} = links.inner_into (levels.map (·{put_})) := (Level.meant_given).trans (congrArg (Level.meant · _) (named_instL put_))
  unfold Links.reading
  simp only [List.length_map]
  repeat' split
  · exact (Chain.kind_instL put_).trans (congrArg _ (levels_instL put_))
  · exact untyped_instL put_
  · rw [Chain.recursor_instL, levels_instL, inner, into_]
  · exact untyped_instL put_
  · exact (Chain.word_instL put_).trans (congrArg (fun levels => Chain.word _ levels _) (levels_instL put_))
  · exact untyped_instL put_
  · exact untyped_instL put_
theorem Equating.reading_instL {equating : Equating} {η : Head ζ (.inductive Eq.sig)} {id : Int} {ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ') {levels : List (Metalean.Level ℓ)} : (equating.reading η id levels){put_} = equating.reading η id (levels.map (·{put_})) := by
  have named := fun {names : List String} name => congrFun (named_instL (names := names) (levels := levels) put_) name
  unfold Equating.reading
  simp only [List.length_map]
  repeat' split
  · rw [Equals.type_word_instL, named]
  · exact untyped_instL put_
  · rw [Equals.case_word_instL, named]
  · exact untyped_instL put_
  · rw [Equals.recursor_word_instL, named, named]
  · exact untyped_instL put_
/-- The words of the types without parameters, the equalities, the texts and the counts keep under other levels. -/
theorem Placed.steady {E : Env ζ} (placed : Placed world chains E) (linked : world.Linked chains layers equalities) : (placed.words equalities).Steady (world.ground chains [] equalities) where
  constant := fun id is _ _ levels put_ => by
    rcases is with (⟨links, among, inside⟩ | ⟨_, none_, _⟩ | ⟨equating, among, inside⟩) | is
    · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
      unfold Placed.words
      rw [readings_own linked (place := ⟨place, low⟩) inside, readings_own linked (place := ⟨place, low⟩) inside]; exact Links.reading_instL put_
    · cases none_
    · unfold Placed.words
      rw [readings_equating linked among inside, readings_equating linked among inside]; exact Equating.reading_instL put_
    · unfold Placed.words
      rw [readings_text linked is, readings_text linked is, List.length_map]
      split
      · exact Chain.texts_instL put_
      · exact untyped_instL put_
  number := fun count {ℓ ℓ'} put_ => by
    change (placed.number count){put_} = placed.number count
    cases counting : world.counting with
    | none => rw [placed.uncounted counting, placed.uncounted counting]; exact untyped_instL put_
    | some counts =>
      obtain ⟨place, zero, successor, _, _, _, _, _, _, is⟩ := placed.numbers counts counting
      have word := fun case => (Chain.word_instL (η := placed.heads place) (levels := by_place _ []) (case := case) (n := 0) put_).trans (congrArg (fun levels => Chain.word _ levels case) (levels_instL (levels := []) put_))
      induction count with
      | zero => rw [(is (ℓ := ℓ)).1, (is (ℓ := ℓ')).1]; exact word zero
      | succ count ih => rw [(is (ℓ := ℓ)).2, (is (ℓ := ℓ')).2, Expr.instL_app, ih]; exact congrArg (Expr.app · _) (word successor)
  text := fun _ _ _ put_ => Chain.spelled_instL put_
  projection := fun _ _ _ _ _ put_ _ => untyped_instL put_
/-- The same types, in a larger environment. -/
def Placed.moved {E : Env ζ} {E' : Env ζ'} (placed : Placed world chains E) (pre : Env.Prefix E E') (sane : E' ⊢ ok) : Placed world chains E' where
  sane := sane
  text := placed.text.map pre.sigs
  text_at := by rw [Env.get_map pre, Entry.block_map, placed.text_at]; exact (Chain.lettered letters).declarable_right.still pre.sigs
  same := placed.same.map pre.sigs
  same_at := by rw [Env.get_map pre, Entry.block_map, placed.same_at]; exact Eq.block_map pre.sigs
  heads := fun place => (placed.heads place).map pre.sigs
  each := fun place => by rw [Env.get_map pre, Entry.block_map, placed.each]; exact chains[place].chain.declarable_right.still pre.sigs
  number := fun count {_} => (placed.number count).map pre.sigs
  uncounted := fun none_ count {_} => (congrArg (Expr.map pre.sigs) (placed.uncounted none_ count)).trans (untyped_map _)
  numbers := fun counting known => by
    obtain ⟨place, zero, successor, a, b, c, d, e, f, is⟩ := placed.numbers counting known
    exact ⟨place, zero, successor, a, b, c, d, e, f, fun {ℓ} => ⟨by rw [(is (ℓ := ℓ)).1]; exact Chain.word_map _, fun count => by rw [(is (ℓ := ℓ)).2, Expr.map]; exact congrArg (Expr.app · _) (Chain.word_map _)⟩⟩
  operation := fun what {_} => (placed.operation what).map pre.sigs
  joins := fun {_} => (congrArg (Expr.map pre.sigs) placed.joins).trans (Chain.joining_map _)
  untrue := fun none_ {_} => (congrArg (Expr.map pre.sigs) (placed.untrue none_)).trans (Chain.joining_map _)
  compares := fun yes no known => by
    obtain ⟨place, one, two, a, b, c, d, e, is⟩ := placed.compares yes no known
    exact ⟨place, one, two, a, b, c, d, e, fun {ℓ} => by
      refine (congrArg (Expr.map pre.sigs) is).trans ((Chain.comparing_map _).trans ?_)
      unfold comparison; congr 1 <;> first | exact Chain.kind_map _ | exact Chain.word_map _⟩
/-- What each word is read as there is what it was read as before. -/
theorem Placed.moved_alike {E : Env ζ} {E' : Env ζ'} (placed : Placed world chains E) (pre : Env.Prefix E E') (sane : E' ⊢ ok) : (placed.words equalities).Alike pre.sigs ((placed.moved pre sane).words equalities) fun _ => True where
  constant := fun id _ _ levels => by
    simp only [Placed.words, readings, Placed.moved]
    split
    · exact Links.reading_map
    split
    · exact Equating.reading_map
    split
    · rfl
    split
    · exact Chain.texts_map _
    · exact untyped_map _
  number := fun _ {_} => rfl
  text := fun _ {_} => Chain.spelled_map _
  projection := fun _ _ _ {_ _} _ => untyped_map _

/-! ### One type after the other -/

/-- An environment without axioms of its own that declares all types of a world, each by the words of those before it. -/
theorem World.Linked.placed (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ), Formed E (placed.words equalities) layers M := by
  suffices ∀ older, world.Laid chains equalities older → (∀ layer ∈ older, layer ∈ layers) → ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ), Formed E (placed.words equalities) older M from
    this layers linked.laid fun _ => id
  intro older laid
  induction laid with
  | none => exact fun _ => let ⟨ζ, E, since, ⟨placed⟩⟩ := linked.placed_first; ⟨ζ, E, since, placed, _, .none⟩
  | @more layer older laid _ fits ih =>
    intro less
    have less_ := fun layer among => less layer (List.mem_cons_of_mem _ among)
    obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, M, formed⟩ := ih less_
    cases layer with
    | value one => exact ⟨ζ, E, ⟨since, axiomless⟩, placed, _, .value formed⟩
    | types pattern =>
    obtain ⟨right, _, _, fits⟩ := fits
    have stands := (linked.grounded (ℓ := pattern.names.length) lets laid less_ shut placed (placed.steady linked) formed M.constant fun _ _ _ _ => rfl).1
    obtain ⟨shut, all⟩ := linked.only_stands shut laid placed.sane (formed.part fun _ _ {_ _} _ => rfl) stands
    have said := Pattern.Fits.right placed.sane shut all fits right
    let opened := (pattern.text M).opening_said
    have sane : (E.snoc (.inductive opened.block)) ⊢ ok := .snoc placed.sane (.inductive (opened.block_right placed.sane said (Branching.Text.opening_placed said)))
    let pre : Env.Prefix E (E.snoc (.inductive opened.block)) := .step .refl
    obtain ⟨M', formed', alike⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre sane) fun _ among => (linked.patterned _ (less_ _ among)).1.said
    have same : (pattern.text M).map pre.sigs = pattern.text M' := (Pattern.text_same right.said (among := fun _ => True) .anything alike).is rfl rfl
    refine ⟨_, _, ⟨.step since, .step axiomless (by rintro ⟨⟩)⟩, placed.moved pre sane, _, .more (Branching.itself (pattern.text M).opening ((pattern.text M).map pre.sigs) .here) formed' ?_ Pattern.itself_numbered⟩
    rw [← same]
    exact Branching.itself_stays (opened.map pre.sigs) ((Branching.Text.opening_placed said).map pre) ((congrArg Entry.block (Env.get_here E (.inductive opened.block))).trans (opened.block_map _)) (said.map pre)
#print axioms World.Linked.placed
/-- And one that has the quotients over the equality of these types besides. -/
theorem World.Linked.placed_divided (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ) (η : Head ζ .init_quot), (E.get η).eqHead = placed.same ∧ Formed E (placed.words equalities) layers M := by
  obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, M, formed⟩ := linked.placed lets shut
  have sane : (E.snoc (.init_quot placed.same)) ⊢ ok := .snoc placed.sane (.quot placed.same_at)
  let pre : Env.Prefix E (E.snoc (.init_quot placed.same)) := .step .refl
  obtain ⟨M', formed', _⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre sane) fun _ among => (linked.patterned _ among).1.said
  exact ⟨_, _, ⟨.step since, .step axiomless (by rintro ⟨⟩)⟩, placed.moved pre sane, M', .here, congrArg Entry.eqHead (Env.get_here E (.init_quot placed.same)), formed'⟩
end Language.Kernel
