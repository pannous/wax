/- What the terms of a world are read as is built of what its environment types: an environment where every type has a value types them, and then the smaller one does. -/
import promised
import lowered
import moved
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat}
/-! ### An environment where every type has a value -/

/-- For each type, a value of it. -/
def something : Expr ζ 1 0 := .forallE (.sort (.param 0)) (.var 0)
/-- The environment with that supposed. -/
def Full.of (E : Env ζ) : Env (ζ.snoc (.const .axiom 1)) := E.snoc (.axiom something)
theorem Full.sane {E : Env ζ} (sane : E ⊢ ok) : Full.of E ⊢ ok := .snoc sane (.axiom ⟨_, .forallEDF .sortDF (.var .sortDF) (.var .sortDF)⟩)
theorem Full.is {E : Env ζ} (sane : E ⊢ ok) : Full (Full.of E) := fun {ℓ A} ⟨u, typed⟩ => by
  have word : (Full.of E)[#t[]] ⊢ .const .here (fun _ => u) : .forallE (.sort u) (.var 0) := by
    have := Defeq.constDF (E := Full.of E) (Γ := (#t[] : Ctx _ ℓ 0 0)) (η := .here) (ls := fun _ => u) (l := .imax u.succ u) (by
      rw [Full.of, Env.get_here]; exact .forallEDF .sortDF (.var .sortDF) (.var .sortDF))
    rw [Full.of, Env.get_here] at this; exact this
  exact ⟨_, word.app typed⟩

/-! ### What is read there is of the smaller environment -/

variable {E : Env ζ} {E' : Env ζ'}
/-- It is an expression of the smaller environment, built as readings are. -/
def Old (pre : Env.Prefix E E') (e : Expr ζ' ℓ n) : Prop := ∃ before : Expr ζ ℓ n, Built E before ∧ before.map pre.sigs = e
variable {pre : Env.Prefix E E'}
theorem Old.wk {e : Expr ζ' ℓ n} : Old pre e → Old pre e.wk := fun ⟨before, built, is⟩ => ⟨before.wk, built.renamed _, by rw [← is, Expr.map_wk]⟩
theorem Old.wkClosed {e : Expr ζ' ℓ 0} (old : Old pre e) : ∀ {n : Nat}, Old pre (e.wkClosed (n := n)) := fun {n} => by
  induction n with
  | zero => exact old
  | succ n ih => exact ih.wk
theorem Old.untyped : Old pre (Kernel.untyped : Expr ζ' ℓ n) := ⟨Kernel.untyped, .app (.sort _) (.sort _), untyped_map _⟩
/-- A term is read as such where the words it is made of are. -/
theorem Term.meant_old {M : Meanings ζ'} {given_ : String → Metalean.Level ℓ} {t : Term} (constants : ∀ part ∈ t.named, ∀ levels : List (Metalean.Level ℓ), Old pre (M.constant part.1 levels)) (number : ∀ count, Old pre (M.number count : Expr ζ' ℓ 0)) (text : ∀ value, Old pre (M.text value : Expr ζ' ℓ 0))
    (projection : ∀ owner field, (∀ {n : Nat} (e : Expr ζ' ℓ n), M.projection owner field e = untyped) ∨ ∃ place, ∀ {n : Nat} (e : Expr ζ' ℓ n), M.projection owner field e = .proj place e) :
    ∀ {n : Nat} {free : Int → Expr ζ' ℓ n} {bound : Nat → Expr ζ' ℓ n}, (∀ id, Old pre (free id)) → (∀ index, Old pre (bound index)) → Old pre (t.meant M given_ free bound) := by
  have literal : ∀ {n : Nat} (t : Term), Old pre ((M.literal t : Expr ζ' ℓ 0).wkClosed (n := n)) := fun t => by
    unfold Meanings.literal
    cases t.count with
    | none => exact Old.wkClosed ⟨.prop, .sort _, rfl⟩
    | some count => exact (number count).wkClosed
  have inward_ : ∀ {n : Nat} {bound : Nat → Expr ζ' ℓ n}, (∀ index, Old pre (bound index)) → ∀ index, Old pre (inward bound index) := fun each index => by
    cases index with
    | zero => exact ⟨.var (Fin.last _), .var _, rfl⟩
    | succ index => exact (each index).wk
  induction t with
  | bound index => intro _ _ _ _ bounds; exact bounds index
  | free id => intro _ _ _ frees _; exact frees id
  | sort level => intros; exact ⟨.sort (level.meant given_), .sort _, rfl⟩
  | constant id levels => intros; exact (constants (id, levels.length) (by simp [Term.named]) _).wkClosed
  | numeral | large => intros; exact literal _
  | quoted value => intros; exact (text value).wkClosed
  | apply a b ih jh =>
    intro n free bound frees bounds
    obtain ⟨a', a_, rfl_⟩ := ih (fun part is => constants part (List.mem_append_left _ is)) frees bounds
    obtain ⟨b', b_, rfl'⟩ := jh (fun part is => constants part (List.mem_append_right _ is)) frees bounds
    exact ⟨.app a' b', .app a_ b_, congrArg₂ Expr.app rfl_ rfl'⟩
  | lambda a b ih jh =>
    intro n free bound frees bounds
    obtain ⟨a', a_, rfl_⟩ := ih (fun part is => constants part (List.mem_append_left _ is)) frees bounds
    obtain ⟨b', b_, rfl'⟩ := jh (fun part is => constants part (List.mem_append_right _ is)) (fun id => (frees id).wk) (inward_ bounds)
    exact ⟨.lam a' b', .lam a_ b_, congrArg₂ Expr.lam rfl_ rfl'⟩
  | pi a b ih jh =>
    intro n free bound frees bounds
    obtain ⟨a', a_, rfl_⟩ := ih (fun part is => constants part (List.mem_append_left _ is)) frees bounds
    obtain ⟨b', b_, rfl'⟩ := jh (fun part is => constants part (List.mem_append_right _ is)) (fun id => (frees id).wk) (inward_ bounds)
    exact ⟨.forallE a' b', .function a_ b_, congrArg₂ Expr.forallE rfl_ rfl'⟩
  | letIn a b c ih jh kh =>
    intro n free bound frees bounds
    obtain ⟨a', a_, rfl_⟩ := ih (fun part is => constants part (List.mem_append_left _ (List.mem_append_left _ is))) frees bounds
    obtain ⟨b', b_, rfl'⟩ := jh (fun part is => constants part (List.mem_append_left _ (List.mem_append_right _ is))) frees bounds
    obtain ⟨c', c_, rfl''⟩ := kh (fun part is => constants part (List.mem_append_right _ is)) (fun id => (frees id).wk) (inward_ bounds)
    exact ⟨.letE a' b' c', .let_ a_ b_ c_, by rw [Expr.map, rfl_, rfl', rfl'']; rfl⟩
  | projection owner field of ih =>
    intro n free bound frees bounds
    obtain ⟨a', a_, rfl_⟩ := ih constants frees bounds
    rcases projection owner field with none_ | ⟨place, is⟩
    · rw [Term.meant, none_]; exact .untyped
    · rw [Term.meant, is]; exact ⟨.proj place a', .field place a_, congrArg (Expr.proj place) rfl_⟩


variable {world : World} {all : Dependences} {ground : Int → Prop} {values : Int → Option Term}
theorem World.Grew.lets (grew : world.Grew ground all values) : world.Lets ground := by
  induction grew with
  | start each => exact fun id declared known => .inl (each id declared known)
  | wider _ _ fewer ih => exact fun id declared known => (fewer id declared known).elim .inl fun known => ih id declared known
  | declares _ _ _ _ by_ licensed _ ih =>
    intro other known is
    rename_i id declared _ _ _ _ _ _ _ _
    by_cases same : other = id
    · subst same; rw [World.with_here] at is; cases is; exact .inr (Declared.lone_by by_ licensed.owns)
    · rw [World.with_apart same] at is; exact ih _ _ is
/-- A term is built as such where the words it is made of are. -/
theorem Built.meant {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {t : Term} (constants : ∀ part ∈ t.named, ∀ levels : List (Metalean.Level ℓ), Built E (M.constant part.1 levels)) (number : ∀ count, Built E (M.number count : Expr ζ ℓ 0)) (text : ∀ value, Built E (M.text value : Expr ζ ℓ 0))
    (part : ∀ id field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e) {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} (frees : ∀ id, Built E (free id)) (bounds : ∀ index, Built E (bound index)) : Built E (t.meant M given_ free bound) := by
  have old {n : Nat} {e : Expr ζ ℓ n} (built : Built E e) : Old (.refl : Env.Prefix E E) e := ⟨e, built, Expr.map_refl e⟩
  obtain ⟨before, built, is⟩ := Term.meant_old (pre := .refl) (given_ := given_) (fun part is levels => old (constants part is levels)) (fun count => old (number count)) (fun value => old (text value)) (fun id field => (part id field).imp (fun is {_} e => is e) fun is => ⟨(field - 1).toNat, fun {_} e => is e⟩) (fun id => old (frees id)) fun index => old (bounds index)
  exact (Expr.map_refl before).symm.trans is ▸ built
variable {chains : List Links} {layers : List Layer} {equalities : List Equating}
theorem Built.of {c C : Expr ζ ℓ 0} (typed : E[#t[]] ⊢ c : C) : Built E c := .closed (n := 0) typed
/-- Each word of the world is an expression that has a type in its environment, or nothing. -/
theorem Formed.words_built (linked : world.Linked chains layers equalities) {placed : Placed world chains E} {older : List Layer} (less : ∀ layer ∈ older, layer ∈ layers) {M : Meanings ζ} (formed : Formed E (placed.words equalities) older M) : (∀ id (levels : List (Metalean.Level ℓ)), Built E (M.constant id levels)) ∧ (∀ count, Built E (M.number count : Expr ζ ℓ 0)) ∧ ∀ value, Built E (M.text value : Expr ζ ℓ 0) := by
  have nothing : Built E (untyped : Expr ζ ℓ 0) := .app (.sort _) (.sort _)
  have sane := placed.sane
  have word := fun (place : Fin chains.length) levels case => Built.of (ℓ := ℓ) (Chain.word_typed (levels := levels) (placed.each place) sane .nil case)
  have number : ∀ count, Built E (placed.number count : Expr ζ ℓ 0) := fun count => by
    cases counting : world.counting with
    | none => rw [placed.uncounted counting]; exact nothing
    | some counts =>
      obtain ⟨place, zero, successor, _, _, _, _, _, _, is⟩ := placed.numbers counts counting
      induction count with
      | zero => rw [(is (ℓ := ℓ)).1]; exact word _ _ _
      | succ count ih => rw [(is (ℓ := ℓ)).2]; exact .app (word _ _ _) ih
  have text : ∀ value, Built E ((placed.words equalities).text value : Expr ζ ℓ 0) := fun value => .of (Chain.spelled_typed placed.text_at sane .nil)
  have first : ∀ id (levels : List (Metalean.Level ℓ)), Built E ((placed.words equalities).constant id levels) := fun id levels => by
    simp only [Placed.words, readings]
    split
    · next own =>
      unfold Links.reading; repeat' split
      all_goals first | exact nothing | exact .of (Chain.kind_typed (placed.each _)) | exact word _ _ _ | exact .of (Chain.recursor_typed (placed.each _) sane .nil ((linked.stand _ (List.getElem_mem own.choose.isLt)).1.large levels))
    split
    · unfold Equating.reading; repeat' split
      all_goals first | exact nothing | exact .of (Equals.type_word_typed placed.same_at) | exact .of (Equals.case_word_typed placed.same_at sane) | exact .of (Equals.recursor_word_typed placed.same_at sane)
    split
    · next operates =>
      have joining : Built E (Chain.joining placed.text : Expr ζ ℓ 0) := .of (Chain.joining_typed placed.text_at sane .nil)
      generalize operates.choose = operation
      cases operation with
      | joined => rw [placed.joins]; exact joining
      | equal =>
        cases truths : world.truths with
        | none => rw [placed.untrue truths]; exact joining
        | some both =>
          obtain ⟨place, one, two, _, holds, holds', _, _, is⟩ := placed.compares both.1 both.2 truths
          have a := Chain.word_typed (ℓ := ℓ) (Γ := .nil) (levels := by_place _ []) (placed.each place) sane .nil one
          have b := Chain.word_typed (ℓ := ℓ) (Γ := .nil) (levels := by_place _ []) (placed.each place) sane .nil two
          rw [ite_eq_right (by rw [show chains[place].chain.holds one = false from holds]; decide)] at a
          rw [ite_eq_right (by rw [show chains[place].chain.holds two = false from holds']; decide)] at b
          rw [is]; exact .of (Chain.comparing_typed placed.text_at sane (Chain.kind_typed (placed.each place)) a b .nil)
    split
    · exact .of (Chain.texts_typed placed.text_at)
    · exact nothing
  refine ⟨?_, fun count => by rw [formed.literals.1]; exact number count, fun value => by rw [formed.literals.2]; exact text value⟩
  suffices ∀ {early : List Layer} {M : Meanings ζ}, Formed E (placed.words equalities) early M → (∀ pattern, .types pattern ∈ early → .types pattern ∈ layers) → ∀ id (levels : List (Metalean.Level ℓ)), Built E (M.constant id levels) from this formed fun _ => less _
  intro early M formed
  induction formed with
  | none => exact fun _ => first
  | @value one _ M formed ih =>
    intro within id levels
    have ih := ih fun pattern among => within pattern (List.mem_cons_of_mem _ among)
    simp only [Meanings.valuing, Meanings.but]
    split
    · unfold Valued.reading; split
      · exact .meant (fun part _ => ih part.1) (fun count => by rw [formed.literals.1]; exact number count) (fun value => by rw [formed.literals.2]; exact text value) (formed.part (fun _ _ {_ _} _ => rfl)) (fun _ => .sort _) fun _ => .sort _
      · exact nothing
    · exact ih id levels
  | @more pattern _ M η formed stays _ ih =>
    intro within id levels
    have ih := ih fun pattern among => within pattern (List.mem_cons_of_mem _ among)
    simp only [Meanings.adding]
    split
    · have right := (linked.patterned _ (within _ List.mem_cons_self)).1
      have at_ := stays.here sane
      have said := at_.right
      unfold Pattern.reading; repeat' split
      all_goals first | exact nothing | exact .of (Branching.type_typed at_.toMade said) | exact .of (Branching.case_word_typed at_.toMade said _) | exact .of (Branching.recursor_typed at_ said (Pattern.allowed right levels))
    · exact ih id levels
end Language.Kernel
