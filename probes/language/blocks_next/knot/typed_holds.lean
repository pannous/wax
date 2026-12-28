/- What is typed keeps its promise, by induction on the depth of its run. -/
import typed_comes
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {L : Lexicon} {World : Type} {G : Ground L World} {world world' : World} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects others : List Object} {variables : List (String × Kind)} {gives : Kind} {lists lists' : List Filled} {state state' after : State} {program : Program}

/-- Every form typed does as its type says, in runs of this depth. -/
def Hold (G : Ground L World) (program : Program) (depth : Nat) : Prop := ∀ {variables : List (String × Kind)} {gives kind : Kind} {form : Form}, Types L program variables gives form kind → (variables.map (·.1)).Nodup →
  ∀ {world : World} {beside : List (Nat × Object)} {lists : List Filled} {state : State}, Inside G variables world beside lists state → Comes G variables gives world beside lists state kind (run program depth state form)
/-- Forms one after another. -/
theorem all_hold {depth : Nat} (hold : Hold G program depth) (single : (variables.map (·.1)).Nodup) {forms : List Form} : ∀ {types : List Ty}, AllTypes L program variables gives forms types →
    ∀ {world : World} {lists : List Filled} {state : State}, Inside G variables world beside lists state → match runAll (run program depth) state forms with
      | (after, .inl values) => ∃ world' lists', Later G world beside lists state.objects world' beside lists' after.objects ∧ Inside G variables world' beside lists' after ∧ Each (G.is world' (G.shown world' (opened lists' ++ beside) after.objects)) types values
      | (after, .inr ending) => ∀ kind, Comes G variables gives world beside lists state kind (after, ending) := by
  induction forms with
  | nil => intro types typed world lists state inside; cases typed; exact ⟨world, lists, .same, inside, .nil⟩
  | cons form forms ih =>
    intro types typed world lists state inside
    cases typed with | cons one more =>
    have first := hold one single inside
    unfold runAll
    generalize run program depth state form = result at first
    obtain ⟨now, ending⟩ := result
    cases ending with
    | value value =>
      obtain ⟨w1, l1, later1, inside1, is⟩ := first
      have rest := ih more inside1
      dsimp only
      generalize runAll (run program depth) now forms = result at rest
      obtain ⟨last, values | ending⟩ := result
      · obtain ⟨w2, l2, later2, inside2, all⟩ := rest
        exact ⟨w2, l2, later1.then later2, inside2, .cons (Ground.is_later is later2.grows later2.sees) all⟩
      · exact fun kind => (rest kind).since later1
    | _ => exact fun kind => first.passes (by nofun)

theorem closing (G : Ground L World) (world : World) (beside : List (Nat × Object)) (lists : List Filled) (objects : List Object) : Sees (G.shown world (opened lists ++ beside) objects) (G.shown world beside objects) :=
  Ground.shown_fewer fun _ is => List.mem_append_right _ is
/-- What a function filled goes where it returns. -/
theorem Done.leaves {kind : Kind} {value : Value} {held : List (String × Value)} (h : Done G variables world beside [] state after kind value) : Left G world beside state.objects { after with locals := held } kind value := by
  have empty : opened [] ++ beside = beside := rfl
  cases kind with
  | plain of =>
    obtain ⟨w, l, later, inside, is⟩ := h
    have sees : Sees _ _ := closing G w beside l after.objects
    exact ⟨w, later.grows, Sees.then later.sees sees, inside.fine.later (G.fewer (before := []) inside.fine.good) (G.still _) sees, Ground.is_later is (G.still _) sees⟩
  | filling of =>
    obtain ⟨w, l, address, items, rfl, later, inside, each⟩ := h
    have sees : Sees _ _ := closing G w ((address, .list items) :: beside) l after.objects
    exact ⟨w, address, items, rfl, later.grows, Sees.then later.sees sees, inside.fine.later (G.fewer (before := []) inside.fine.good) (G.still _) sees, fun item among => Ground.is_later (each item among) (G.still _) sees⟩
theorem runAll_after (step : State → Form → State × Outcome) (more : List Form) (forms : List Form) : ∀ state, runAll step state (forms ++ more) = match runAll step state forms with
    | (now, .inl values) => match runAll step now more with
      | (last, .inl others) => (last, .inl (values ++ others))
      | (last, .inr ending) => (last, .inr ending)
    | (now, .inr ending) => (now, .inr ending) := by
  induction forms with
  | nil => intro state; simp only [List.nil_append, runAll]; rcases runAll step state more with ⟨_, _ | _⟩ <;> rfl
  | cons form forms ih =>
    intro state
    simp only [List.cons_append, runAll]
    rcases step state form with ⟨now, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> try rfl
    simp only [ih]
    rcases runAll step now forms with ⟨now', values | _⟩
    · dsimp only; rcases runAll step now' more with ⟨_, _ | _⟩ <;> rfl
    · rfl
/-- A function whose body is typed does what its signature says. -/
theorem answers {depth : Nat} (hold : ∀ less, less ≤ depth → Hold G program less) {function : Function} {signature : Signature} (single : (variables.map (·.1)).Nodup)
    (within : ∀ one ∈ signature.held ++ function.parameters.zip signature.given, (one.1, Kind.plain one.2) ∈ variables) (body : Body L program variables signature.gives function.body) : Answers G program depth function signature := by
  obtain ⟨key, parameters, form⟩ := function
  dsimp only at within body
  intro world beside held values globals objects world' fine keeps each
  dsimp only
  have inside : Inside G variables world beside [] ⟨held ++ parameters.zip values, globals, objects, world'⟩ := by
    refine ⟨fine, by simp, fun name kind among value there => ?_⟩
    have : ∃ of, (name, of) ∈ signature.held ++ parameters.zip signature.given ∧ G.is world (G.shown world beside objects) of value := by
      simp only [List.lookup_append] at there
      cases is : held.lookup name with
      | some found =>
        simp only [is, Option.some_or, Option.some.injEq] at there; subst there
        exact (keeps name found is).imp fun _ is => ⟨List.mem_append_left _ is.1, is.2⟩
      | none =>
        simp only [is, Option.none_or] at there
        exact (zip_lookup each there).imp fun _ is => ⟨List.mem_append_right _ is.1, is.2⟩
    obtain ⟨of, among', is⟩ := this
    exact one_kind single (within _ among') among ▸ is
  generalize begin : State.mk (held ++ parameters.zip values) globals objects world' = start at inside ⊢
  have same : start.objects = objects := by rw [← begin]
  cases body with
  | whole typed =>
    have comes := hold depth (Nat.le_refl _) typed single inside
    generalize run program depth start form = result at comes ⊢
    obtain ⟨after, ending⟩ := result
    rw [← same]
    cases ending <;> first | trivial | exact comes.leaves (held := after.locals)
  | @filled forms types name of typed among gives_ =>
    match depth with
    | 0 => trivial
    | depth + 1 =>
      have all := all_hold (hold depth (by omega)) single typed inside
      rw [run.eq_def]; dsimp only
      rw [runAll_after]
      generalize runAll (run program depth) start forms = result at all ⊢
      obtain ⟨now, values | ending⟩ := result
      · obtain ⟨w, l, later, inside', -⟩ := all
        dsimp only [runAll]
        match depth with
        | 0 => trivial
        | depth + 1 =>
          rw [run.eq_def]; dsimp only
          cases is : now.read name with
          | none => trivial
          | some value =>
            dsimp only
            obtain ⟨address, items, rfl, there⟩ := inside'.locals name _ among value is
            obtain ⟨before, behind, split_⟩ := List.append_of_mem there
            have lone : opened l ++ beside = opened before ++ ((address, .list items) :: (opened behind ++ beside)) := by rw [split_]; simp [opened]
            have good := inside'.fine.good
            rw [lone] at good
            have apart := G.apart good
            have shown_ := Ground.shown_there (G := G) (world := w) (G.there good (one := (address, .list items)) (by simp)) apart.1 (by have := apart.2; simp only [List.any_append, Bool.or_eq_false_iff] at this ⊢; exact this.2.2)
            have sees : Sees _ _ := closing G w beside l now.objects
            rw [show last (values ++ [Value.object address]) = .object address by simp [last], gives_, ← same]
            exact ⟨w, later.grows, Sees.then later.sees sees, inside'.fine.later (G.fewer (before := []) inside'.fine.good) (G.still _) sees, .list shown_ fun item one => Ground.is_later (inside'.filled _ there item one) (G.still _) sees⟩
      · have comes := all signature.gives
        dsimp only
        rw [← same]
        cases ending <;> first | trivial | exact comes.leaves (held := now.locals)
end Language.Forms.Typing
