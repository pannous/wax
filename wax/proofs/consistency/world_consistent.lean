/- A world that came by the rules' steps proves no falsehood: with equalities, whatever promises were kept later, and where a value of its type vouches for whatever is only supposed. -/
import promised
import normal_forms
import moved
import shortcuts
import quotients_stand
import derivations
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
theorem Built.renamed {e : Expr ζ ℓ n} (built : Built E e) : ∀ {m : Nat} (ρ : Ren n m), Built E (e.rename ρ) := by
  induction built with
  | var i => exact fun ρ => .var _
  | sort u => exact fun ρ => .sort u
  | app _ _ ih jh => exact fun ρ => .app (ih ρ) (jh ρ)
  | lam _ _ ih jh => exact fun ρ => .lam (ih ρ) (jh _)
  | function _ _ ih jh => exact fun ρ => .function (ih ρ) (jh _)
  | let_ _ _ _ ih jh kh => exact fun ρ => .let_ (ih ρ) (jh ρ) (kh _)
  | field place _ ih => exact fun ρ => .field place (ih ρ)
  | closed typed => intro m ρ; rw [← Expr.subst_vars, Expr.wkClosed_subst]; exact .closed typed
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

/-! ### Consistent -/

variable {world : World} {all : Dependences} {ground : Int → Prop} {values vouching : Int → Option Term} {words : Meanings ζ}
/-- The value a declaration was let in with, or the one that vouches for it where it is only supposed. -/
def vouched_values (world : World) (values vouching : Int → Option Term) : Int → Option Term := fun id => match values id with
  | some value => some value
  | none => match world.declared id with
    | some ⟨_, _, .postulate⟩ => vouching id
    | _ => none
theorem vouched_told (history : world.History ground all values) {id : Int} {declared : Declared} (apart : ¬ ground id) (known : world.declared id = some declared) :
    (∀ value operation, vouched_values world values vouching id = some value → declared.kind ≠ .texts operation) ∧ ∀ used, Uses (declared.type :: (vouched_values world values vouching id).toList) used → (all.vouched vouching).Names id used := by
  obtain ⟨operates, names⟩ := history.told apart known
  unfold vouched_values
  cases is : values id with
  | some value => exact ⟨fun _ operation _ => operates value operation is, fun used uses => Dependences.vouched_names.mpr (.inl (names used (by rw [is]; exact uses)))⟩
  | none =>
    obtain ⟨levels, type, kind⟩ := declared
    have type_ : ∀ used, type.uses used → (all.vouched vouching).Names id used := fun used uses => Dependences.vouched_names.mpr (.inl (names used ⟨_, List.mem_cons_self, uses⟩))
    rw [known]
    cases kind with
    | postulate =>
      refine ⟨fun _ _ _ => nofun, fun used ⟨term, among, uses⟩ => ?_⟩
      rcases List.mem_cons.mp among with rfl | among
      · exact type_ used uses
      · exact Dependences.vouched_names.mpr (.inr ⟨term, by simpa using among, uses⟩)
    | _ => exact ⟨fun _ _ is => (by cases is), fun used ⟨term, among, uses⟩ => type_ used (by simp at among; exact among ▸ uses)⟩
/-- Each constant of the whole world has its type once each that is only supposed is read as the value that vouches for it: that one was judged where the others were whatever they may be. -/
theorem World.Grew.vouched_typed (full : Full E) (rests : world.Rests ℓ ground E words) (grew : world.Grew ground all values) (vouched : world.Vouched all ground vouching) {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0}
    (grounded : ∀ id, ground id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels) (reads : ∀ id declared, ¬ ground id → world.declared id = some declared → ReadAs ℓ E words constant id declared (vouched_values world values vouching id)) : Reads ℓ E words constant world ground values := by
  have history := grew.history
  have founded : WellFounded fun used id => (all.vouched vouching).Names id used := by simpa only [Dependences.vouched_names] using vouched.founded
  have self : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
  -- each, once all it comes to is read as what vouches for it: the rest is read as some value of its type
  have supposed : ∀ id last, (all.vouched vouching).Reaches id last → ∀ declared, ¬ ground last → world.declared last = some declared → declared.kind = .postulate → values last = none → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length →
      E[#t[]] ⊢ constant last levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop := fun id => by
    induction founded.apply id with
    | intro id _ ih =>
      intro last reaches
      cases reaches with
      | through names rest => exact ih _ names last rest
      | here =>
        intro declared apart known kind none_ levels long
        let kept : Int → Prop := fun other => ground other ∨ ∃ used, (all.vouched vouching).Names id used ∧ (all.vouched vouching).Reaches used other
        have told := fun other declared (stays : ¬ kept other) (is : world.declared other = some declared) => history.told (fun inside => stays (.inl inside)) is
        obtain ⟨as_before, anew_⟩ := anew_is (E := E) (words := words) (constant := constant) (kept := kept) founded fun other declared stays is => ⟨(told other declared stays is).1, fun used uses => Dependences.vouched_names.mpr (.inl ((told other declared stays is).2 used uses))⟩
        generalize anew E words constant world kept values founded = now at as_before anew_
        have further {used other last : Int} (reaches : (all.vouched vouching).Reaches used other) (names : (all.vouched vouching).Names other last) : (all.vouched vouching).Reaches used last := by
          induction reaches with
          | here => exact .through names .here
          | through step _ ih => exact .through step (ih names)
        have before : Reads ℓ E words now world ground values := ⟨fun other inside {_} levels => (as_before other (.inl inside) levels).trans (grounded other inside levels), fun other declared apart' is => by
          by_cases stays : kept other
          · obtain ⟨used, names, reaches⟩ := stays.resolve_left apart'
            have named := (vouched_told (vouching := vouching) history apart' is).2
            have alike := fun last uses {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => as_before last (.inr ⟨used, names, further reaches (named last uses)⟩) levels
            have read := (reads other declared apart' is).alike (as_before other stays) alike
            cases value : values other with
            | some value_ => rwa [show vouched_values world values vouching other = some value_ by simp only [vouched_values, value]] at read
            | none =>
              refine ⟨read.short, nofun, read.operates, fun kind' _ levels long _ => ?_⟩
              rw [as_before other stays, show declared.type.means (words.but now) (by_name declared.levels levels) (fun _ => .prop) = declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => (.prop : Expr ζ _ 0) from
                Term.meant_named fun part inside _ levels => alike _ ⟨_, List.mem_cons_self, Term.uses_named inside⟩ levels]
              exact ih used names other reaches declared apart' is kind' value levels long
          · exact anew_ other declared stays is full⟩
        obtain ⟨value, is, licensed⟩ := (vouched.each id declared known kind).resolve_left apart
        have value_is : vouched_values world values vouching id = some value := by
          obtain ⟨_, _, _⟩ := declared; cases kind; simp only [vouched_values, none_, known, is]
        have all_ := rests.all_stand self history before (grew.typed full rests self before)
        have takes : Takes ℓ E (words.but now) world := fun _ _ _ _ _ _ => all_
        have holds {given_ : String → Metalean.Level ℓ} {t : Term} : Holds E (words.but now) world given_ #t[] (fun _ => .prop) .none t := ⟨fun _ _ => all_ _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
        obtain ⟨_, _, type_typed, _⟩ := licensed.typed
        obtain ⟨_, value_typed, same⟩ := licensed.valued value rfl
        have t_ := (type_typed.sound rests.shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))).1
        obtain ⟨v_, whole, _, _⟩ := value_typed.sound rests.shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))
        obtain ⟨_, g_⟩ := v_.regular
        have typed := Defeq.defeqDF (same.sound rests.shut takes rests.sane .nil whole type_typed.whole holds holds g_ t_) v_
        have named := (vouched_told (vouching := vouching) history apart known).2
        have alike : ∀ t ∈ [declared.type, value], t.means (words.but now) (by_name declared.levels levels) (fun _ => .prop) = t.means (words.but constant) (by_name declared.levels levels) fun _ => (.prop : Expr ζ ℓ 0) := fun t among =>
          Term.meant_named fun part inside _ levels => as_before _ (.inr ⟨_, named _ ⟨t, by rw [value_is]; exact among, Term.uses_named inside⟩, .here⟩) levels
        rw [alike declared.type (by simp), alike value (by simp)] at typed
        rw [(reads id declared apart known).gives value value_is levels long]; exact typed
  exact ⟨grounded, fun id declared apart known => by
    have read := reads id declared apart known
    cases value : values id with
    | some value_ => rwa [show vouched_values world values vouching id = some value_ by simp only [vouched_values, value]] at read
    | none => exact ⟨read.short, nofun, read.operates, fun kind _ levels long _ => supposed id id .here declared apart known kind value levels long⟩⟩
#print axioms World.Grew.vouched_typed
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
/-- Each value a declaration was let in with is one of no ground, closed, and names no level parameter but its declaration's. -/
theorem World.Grew.values_shut (grew : world.Grew ground all values) : ∀ id value, values id = some value → ¬ ground id ∧ ∀ declared, world.declared id = some declared → value.Shut declared.levels := by
  induction grew with
  | start => exact fun _ _ => nofun
  | wider _ _ fewer ih => exact fun id value is => ⟨(ih id value is).1, fun declared known => (ih id value is).2 _ ((fewer id declared known).resolve_left (ih id value is).1)⟩
  | @declares _ _ _ id declared _ _ offered _ apart _ _ _ licensed _ ih =>
    intro other value is
    by_cases same : other = id
    · subst same
      have is : offered = some value := (ite_eq_left rfl).symm.trans is
      obtain ⟨_, typed, _⟩ := licensed.valued value is
      refine ⟨apart, fun declared known => ?_⟩
      cases World.with_here.symm.trans known
      exact ⟨typed.whole, List.eq_nil_iff_forall_not_mem.mpr fun id inside => typed.known id inside rfl, licensed.owns _ (by simp [is])⟩
    · have is := (ite_eq_right same).symm.trans is
      exact ⟨(ih other value is).1, fun declared known => (ih other value is).2 _ ((World.with_apart same).symm.trans known)⟩
variable {chains : List Links} {layers : List Layer} {equalities : List Equating}
theorem Built.of {c C : Expr ζ ℓ 0} (typed : E[#t[]] ⊢ c : C) : Built E c := .closed (n := 0) typed
/-- Each word of the world is an expression that has a type in its environment, or nothing. -/
theorem Formed.words_built (linked : world.Linked chains layers equalities) {placed : Placed world chains E} {M : Meanings ζ} (formed : Formed E (placed.words equalities) layers M) : (∀ id (levels : List (Metalean.Level ℓ)), Built E (M.constant id levels)) ∧ (∀ count, Built E (M.number count : Expr ζ ℓ 0)) ∧ ∀ value, Built E (M.text value : Expr ζ ℓ 0) := by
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
  suffices ∀ {early : List Layer} {M : Meanings ζ}, Formed E (placed.words equalities) early M → (∀ pattern, .types pattern ∈ early → .types pattern ∈ layers) → ∀ id (levels : List (Metalean.Level ℓ)), Built E (M.constant id levels) from this formed fun _ => id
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
variable {parting : Option Parting}
/-- What is no type with cases stands by itself: the type of the texts, the quotients, and each declaration let in by itself. -/
theorem World.Linked.lets (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values) : world.Lets (grounds chains layers equalities) := fun id declared known => (grew.lets id declared known).elim (fun inside => by
    rcases inside with (inside | is) | ⟨one, among, inside⟩
    · exact .inl inside
    · obtain ⟨_, same, there, _⟩ := linked.texts _ is
      cases same; cases known.symm.trans there
      exact .inr (Declared.lone_by (law := false) (offered := none) .supposed (by simp [Term.Owns, Term.parameters, Level.parameters]))
    · exact .inr ((divided.right one among).2.1.lone inside known)) .inr
/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values, types whose cases hold nothing or one value of the type itself, types whose fields name types declared before, equalities, quotients, texts and the counts' literals, whatever was promised first, where a value of its type vouches for whatever else is only supposed; nor in one where functions are computed at once besides, whose own values compute to the same once what is opaque is opened. -/
theorem consistent_world {bound : World} (is : bound.unbound = world) (computed : bound.Computed values) (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values)
    (vouched : world.Vouched all (fun id => world.block id ≠ none ∨ world.text = some (.constant id []) ∨ ∃ one ∈ parting, id ∈ one.ids) vouching) : ¬ ∃ proof, Typed bound .none proof falsehood := by
  have lets := linked.lets divided grew
  have shut : world.Shut := linked.settled.shut (linked.owned lets)
  have based := linked.based lets
  have history := grew.history
  have vouched : world.Vouched all (world.basis chains layers equalities parting) vouching := ⟨fun id declared known kind => (vouched.each id declared known kind).imp_left fun is => is.elim (fun is => .inl (.inl (linked.blocks_ground is))) (Or.imp_left .inr), vouched.founded⟩
  obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, before_, η, own, formed⟩ := linked.placed_divided lets shut
  -- the same types where every type has a value
  let pre : Env.Prefix E (Full.of E) := .step .refl
  let placed' := placed.moved pre (Full.sane placed.sane)
  have own' : ((Full.of E).get (η.map pre.sigs)).eqHead = placed'.same := by rw [Env.get_map pre, Entry.eqHead_map, own]; rfl
  obtain ⟨plain, formed', alike⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre (Full.sane placed.sane)) fun _ among => (linked.patterned _ among).1.said
  let words := plain.divided parting (η.map pre.sigs) placed'.same
  obtain ⟨projection_is, number_is, text_is, but_is, constant_is⟩ : words.projection = plain.projection ∧ _ := Meanings.divided_apart
  have rests : world.Rests 0 (world.basis chains layers equalities parting) (Full.of E) words := {
    based := ⟨fun _ _ _ known kind => .inl (based.recursors _ _ _ known kind), fun id is => .inl (based.singles id is), fun _ _ is => .inl (based.shortcuts _ _ is), fun _ known _ is => .inl (based.counts _ known _ is), fun _ known _ is => .inl (based.texts _ known _ is)⟩
    shut
    truths := fun truth ⟨yes, no, kind, truths, there⟩ id uses => by
      obtain ⟨links, among, one, two, names, holds, _, same, _⟩ := linked.truths _ _ truths
      injection same with same
      subst same
      have known := (linked.stand _ among).2.case_is one
      have is : truth = links.word links.type := (congrArg Declared.type (Option.some.inj (there.symm.trans known))).trans (congrArg links.case_type holds)
      subst is
      exact .inl (.inl (.inl ⟨links, among, by rw [show id = links.type from uses]; exact Links.type_among⟩))
    sane := Full.sane placed.sane
    part := fun id apart => by rw [projection_is]; exact linked.unfielded formed' id (by_contra fun is => apart (.inl (based.singles id is)))
    stands := fun constant reads => by
      rw [but_is]
      have beside {id : Int} (is : world.ground chains layers equalities id) : ¬ ∃ one ∈ parting, id ∈ one.ids := fun ⟨one, among, inside⟩ => divided.apart one among id inside is
      obtain ⟨grounded, operated⟩ := linked.grounded lets linked.laid (fun _ among => among) shut placed' (placed'.steady linked) formed' constant fun id is {_} levels => (reads id (.inl is) levels).trans (constant_is id (beside is) levels)
      refine ⟨fun id inside => ?_, fun id declared operation known kind here => operated id declared operation known kind fun {_} levels => (here levels).trans (constant_is id (fun ⟨one, among, inside⟩ => ?_) levels)⟩
      · rcases inside with is | ⟨one, among, inside⟩
        · exact grounded id is
        · obtain ⟨distinct, declared, equating, among', equal⟩ := divided.right one among
          have equality : world.ground chains layers equalities one.equality := .inl (.inr (.inr ⟨equating, among', equal ▸ Equating.type_among⟩))
          refine Parting.all_stand (M := plain.but constant) placed'.same_at own' (Full.sane placed.sane) based declared (divided.apart one among) ⟨distinct, fun id inside {_} levels => (reads id (.inr ⟨one, among, inside⟩) levels).trans (Meanings.divided_own among inside levels), fun {_} level => ?_⟩
            (fun id inside => linked.unfielded formed' id (by_contra fun is => divided.apart one among id inside (based.singles id is))) id inside
          refine (reads _ (.inl equality) _).trans ((constant_is _ (beside equality) _).trans (((formed'.apart fun pattern among other => ?_).1 _).trans ?_))
          · exact linked.beside _ among' _ (equal ▸ Equating.type_among) (.inr ⟨pattern, among, other⟩)
          · refine (readings_equating linked among' (equal ▸ Equating.type_among)).trans ?_
            rw [equal, Equating.reading, ite_eq_left rfl]; simp [by_name]; rfl
      · rcases (divided.right one among).2.1.which inside known with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind }
  have founded : WellFounded fun used id => (all.vouched vouching).Names id used := by simpa only [Dependences.vouched_names] using vouched.founded
  obtain ⟨as_before, anew_⟩ := anew_is (E := Full.of E) (words := words) (constant := words.constant) (world := world) (kept := world.basis chains layers equalities parting) (values := vouched_values world values vouching) founded fun id declared apart known => vouched_told history apart known
  have old_step := fun id {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => anew_step (E := Full.of E) (words := words) (constant := words.constant) (world := world) (kept := world.basis chains layers equalities parting) (values := vouched_values world values vouching) (founded := founded) id levels
  generalize anew (Full.of E) words words.constant world (world.basis chains layers equalities parting) (vouched_values world values vouching) founded = constant at as_before anew_ old_step
  have reads := grew.vouched_typed (Full.is placed.sane) rests vouched as_before fun id declared apart known => anew_ id declared apart known (Full.is placed.sane)
  have self : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
  have all_ := rests.all_stand self history reads (grew.typed (Full.is placed.sane) rests self reads)
  subst is
  have shut_values := grew.values_shut
  have all_ := Stands.bound computed (shut.opened fun id declared value known _ is => (shut_values id value is).2 declared known) (Full.sane placed.sane) all_
    (Stands.opened all_ fun id declared value known _ is levels long => (reads.each id declared (shut_values id value is).1 known).gives value is levels long)
  rintro ⟨proof, typed⟩
  have proven := (typed.sound shut.bound (fun _ _ _ _ _ _ => all_) (Full.sane placed.sane) .nil (given_ := fun _ => (.zero : Metalean.Level 0)) (free := fun _ => .prop) ⟨fun id _ => all_ id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩).1
  -- and what is read is of the smaller environment, which proves no falsehood
  have built_ := formed.words_built linked (ℓ := 0)
  have words_old : ∀ id (levels : List (Metalean.Level 0)), Old pre (words.constant id levels) := fun id levels => by
    by_cases inside : ∃ one ∈ parting, id ∈ one.ids
    · obtain ⟨one, among, inside⟩ := inside
      rw [show words.constant id levels = _ from Meanings.divided_own among inside levels]
      refine ⟨one.reading η placed.same id levels, ?_, Parting.reading_map⟩
      rcases Parting.reading_typed (parting := one) placed.same_at own (id := id) (levels := levels) with is | ⟨_, typed⟩
      · rw [is]; exact .app (.sort _) (.sort _)
      · exact .of typed
    · rw [constant_is id inside]; exact ⟨_, built_.1 id levels, alike.constant id trivial levels⟩
  have number_old : ∀ count, Old pre (words.number count : Expr _ 0 0) := fun count => by rw [number_is]; exact ⟨_, built_.2.1 count, alike.number count⟩
  have text_old : ∀ value, Old pre (words.text value : Expr _ 0 0) := fun value => by rw [text_is]; exact ⟨_, built_.2.2 value, alike.text value⟩
  have projection_old : ∀ owner field, (∀ {n : Nat} (e : Expr _ 0 n), words.projection owner field e = untyped) ∨ ∃ place, ∀ {n : Nat} (e : Expr _ 0 n), words.projection owner field e = .proj place e := fun owner field => by
    rw [projection_is]
    exact (formed'.part (fun _ _ {_ _} _ => rfl) owner field).imp (fun is {_} e => is e) fun is => ⟨(field - 1).toNat, fun {_} e => is e⟩
  have constant_old : ∀ id (levels : List (Metalean.Level 0)), Old pre (constant id levels) := fun id => by
    induction founded.apply id with
    | intro id _ ih =>
      intro levels
      rw [old_step]
      unfold step
      split
      · exact words_old id levels
      next apart =>
      split
      · exact .untyped
      next declared known =>
      split
      · exact words_old id levels
      split
      · split
        · dsimp only
          refine Term.meant_old (fun part inside levels => ?_) ?_ ?_ ?_ (fun _ => ⟨.prop, .sort _, rfl⟩) fun _ => ⟨.prop, .sort _, rfl⟩
          · simp only [Meanings.but]
            split
            · next names => exact ih _ names levels
            · exact ⟨.prop, .sort _, rfl⟩
          · exact number_old
          · exact text_old
          · exact projection_old
        · next operates _ _ none_ =>
          -- nothing is only supposed any more
          exfalso
          obtain ⟨⟨law, by_⟩, _⟩ := (history.each id declared known).resolve_left apart
          unfold vouched_values at none_
          cases value : values id with
          | some _ => rw [value] at none_; cases none_
          | none =>
            rw [value] at none_ by_
            generalize kind : declared.kind = what at by_
            cases by_ with
            | supposed =>
              obtain ⟨_, _, _⟩ := declared
              cases kind
              obtain ⟨_, is, _⟩ := (vouched.each id _ known rfl).resolve_left apart
              rw [known] at none_; simp only [is] at none_; cases none_
            | texts operation => exact operates ⟨operation, kind⟩
      · exact .untyped
  have old : Old pre (proof.means (words.but constant) (fun _ => (.zero : Metalean.Level 0)) fun _ => (.prop : Expr _ 0 0)) :=
    Term.meant_old (M := words.but constant) (fun _ _ => constant_old _) number_old text_old projection_old (fun _ => ⟨.prop, .sort _, rfl⟩) fun _ => ⟨.prop, .sort _, rfl⟩
  obtain ⟨before, built, is⟩ := old
  rw [← is] at proven
  have lower := (built.lowers (pre := pre) placed.sane (Full.sane placed.sane) (τ := Subst.id) (Γ := .nil) .nil fun i => i.elim0).check (A := .falseTy) placed.sane (Full.sane placed.sane) .nil ⟨_, .forallEDF .sortDF (.var .sortDF) (.var .sortDF)⟩ (by rw [Expr.subst_id]; exact proven)
  rw [Expr.subst_id] at lower
  have m := ClassicalEnv.model.{0}.extend since axiomless placed.sane
  simpa using (m.soundness (m.separates placed.sane) (t := .falseTy) lower ![] .nil).mem
#print axioms consistent_world
/-- The same where nothing else is only supposed: what `World.Came.linked` gives. What has the type of the quotients is vouched for by the type itself. -/
theorem consistent_world_plain (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values)
    (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ one ∈ parting, id ∈ one.ids) ∨ declared.type = Quotients.former) : ¬ ∃ proof, Typed world .none proof falsehood := by
  refine consistent_world (vouching := fun _ => some Quotients.carrier) (World.unbound_same linked.shortcuts) (fun id kind _ known => absurd known (linked.shortcuts id kind)) linked divided grew ⟨fun id declared known kind => ?_, ?_⟩
  · rcases supposes_nothing id declared known kind with is | is | is | is
    · exact .inl (.inl is)
    · exact .inl (.inr (.inl is))
    · exact .inl (.inr (.inr is))
    · have own := (linked.owned (linked.lets divided grew)).types _ _ known
      obtain ⟨levels, type, _⟩ := declared
      cases kind; cases is
      exact .inr ⟨_, rfl, Quotients.carrier_vouches own⟩
  · have none_ : ∀ used, ¬ ∃ value, some Quotients.carrier = some value ∧ value.uses used := fun used ⟨_, is, uses⟩ => by cases is; exact Quotients.carrier_bare used uses
    simpa only [none_, or_false] using grew.history.founded
#print axioms consistent_world_plain
end Language.Kernel
