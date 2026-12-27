/- What is typed keeps its promise: one level of depth more. -/
import typed_holds
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {L : Lexicon} {World : Type} {G : Ground L World} {world world' : World} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects others : List Object} {variables : List (String × Kind)} {gives : Kind} {lists lists' : List Filled} {state state' after : State} {program : Program}

/-- What stands is so still for who called. -/
theorem Inside.calls (inside : Inside G variables world beside lists state) {beside' : List (Nat × Object)} (later : Later G world beside lists state.objects world' beside' lists after.objects) (fine : Fine G world' (opened lists ++ beside') after.globals after.objects) :
    Inside G variables world' beside' lists { after with locals := state.locals } :=
  ⟨fine, fun one among item is => Ground.is_later (inside.filled one among item is) later.grows later.sees, fun name kind among value is => (inside.locals name kind among value is).later later⟩
/-- What a call leaves is there for who called. -/
theorem Left.done {kind : Kind} {value : Value} (inside : Inside G variables world beside lists state) (left : Left G world (opened lists ++ beside) state.objects after kind value) : Done G variables world beside lists state { after with locals := state.locals } kind value := by
  cases kind with
  | plain of =>
    obtain ⟨w, grows, sees, fine, is⟩ := left
    have later : Later G world beside lists state.objects w beside lists after.objects := ⟨grows, sees, fun _ _ items is => ⟨items, is⟩⟩
    exact ⟨w, lists, later, inside.calls later fine, is⟩
  | filling of =>
    obtain ⟨w, address, items, rfl, grows, sees, fine, each⟩ := left
    have turned : Sees (G.shown w ((address, .list items) :: (opened lists ++ beside)) after.objects) (G.shown w (opened lists ++ (address, .list items) :: beside) after.objects) :=
      Ground.shown_fewer fun one is => by simp only [List.mem_append, List.mem_cons] at is ⊢; rcases is with is | is | is <;> simp [is]
    have later : Later G world beside lists state.objects w ((address, .list items) :: beside) lists after.objects := ⟨grows, Sees.then sees turned, fun _ _ items is => ⟨items, is⟩⟩
    exact ⟨w, lists, address, items, rfl, later, inside.calls later (fine.later (G.turns fine.good) (G.still _) turned), fun item among => Ground.is_later (each item among) (G.still _) turned⟩
/-- A call of a function that does what its signature says. -/
theorem Answers.comes {depth : Nat} {function : Function} {signature : Signature} (answer : Answers G program depth function signature) (inside : Inside G variables world beside lists state) {held : List (String × Value)} {values : List Value}
    (keeps : ∀ name value, held.lookup name = some value → ∃ of, (name, of) ∈ signature.held ∧ G.is world (G.shown world (opened lists ++ beside) state.objects) of value) (each : Each (G.is world (G.shown world (opened lists ++ beside) state.objects)) signature.given values) :
    Comes G variables gives world beside lists state signature.gives ({ (run program depth { state with locals := held ++ function.parameters.zip values } function.body).1 with locals := state.locals }, called (run program depth { state with locals := held ++ function.parameters.zip values } function.body).2) := by
  have left := answer world (opened lists ++ beside) held values state.globals state.objects state.world inside.fine keeps each
  generalize run program depth _ function.body = result at left ⊢
  obtain ⟨after, ending⟩ := result
  cases ending <;> first | trivial | exact Left.done inside left

/-- What the names a function value holds stand for. -/
theorem held_read : ∀ {names : List String} {values : List Value}, names.mapM state.read = some values → ∀ name value, (names.zip values).lookup name = some value → name ∈ names ∧ state.read name = some value
  | [], _, _, name, value, there => by simp at there
  | first :: names, values, is, name, value, there => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨one, at_, more, rest, rfl⟩ := is
    simp only [List.zip_cons_cons, List.lookup_cons] at there
    split at there
    · next same => cases there; rw [show name = first by simpa using same]; exact ⟨List.mem_cons_self .., at_⟩
    · exact (held_read rest name value there).imp (List.mem_cons_of_mem _) id
theorem lookup_there {α : Type} : ∀ {all : List (String × α)} {name : String}, name ∈ all.map (·.1) → ∃ one, all.lookup name = some one ∧ (name, one) ∈ all
  | [], _, h => by simp at h
  | (first, one) :: all, name, h => by
    simp only [List.lookup_cons]
    split
    · next same => exact ⟨one, rfl, by simp [show name = first by simpa using same]⟩
    · next other =>
      have : name ∈ all.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left fun same => by simp [same] at other
      exact (lookup_there this).imp fun _ is => ⟨is.1, List.mem_cons_of_mem _ is.2⟩
/-- An item added to a list that is being filled. -/
theorem Inside.adds (inside : Inside G variables world beside lists state) {address : Nat} {of : Ty} {items : List Value} {value : Value} (there : (address, of, items) ∈ lists) (is : G.is world (G.shown world (opened lists ++ beside) state.objects) of value) :
    state.items address = some items ∧ Done G variables world beside lists state { state with objects := state.objects.set address (.list (items ++ [value])) } (.plain .any) .nothing := by
  obtain ⟨before, behind, rfl⟩ := List.append_of_mem there
  have lone : ∀ items, opened (before ++ (address, of, items) :: behind) ++ beside = opened before ++ (address, .list items) :: (opened behind ++ beside) := fun items => by simp [opened]
  have good := inside.fine.good
  rw [lone] at good
  have at_ := G.there good (one := (address, .list items)) (by simp)
  refine ⟨by simp [State.items, at_], ?_⟩
  have shown_ : G.shown world (opened (before ++ (address, of, items ++ [value]) :: behind) ++ beside) (state.objects.set address (.list (items ++ [value]))) = G.shown world (opened (before ++ (address, of, items) :: behind) ++ beside) state.objects :=
    (Ground.shown_set (by simp [opened])).trans (Ground.shown_same (by simp [opened]))
  have later : Later G world beside (before ++ (address, of, items) :: behind) state.objects world beside (before ++ (address, of, items ++ [value]) :: behind) (state.objects.set address (.list (items ++ [value]))) := by
    refine ⟨G.still _, by rw [shown_]; exact fun there _ => there, fun a of' items' among => ?_⟩
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at among ⊢
    rcases among with among | ⟨rfl, rfl, rfl⟩ | among
    · exact ⟨_, .inl among⟩
    · exact ⟨_, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨_, .inr (.inr among)⟩
  refine ⟨world, _, later, ⟨?_, ?_, fun name kind among value is => (inside.locals name kind among value is).later later⟩, .any _⟩
  · exact inside.fine.later (by rw [lone]; exact G.changes _ good) later.grows later.sees
  · intro one among item its
    dsimp only
    rw [shown_]
    simp only [List.mem_append, List.mem_cons] at among
    rcases among with among | rfl | among
    · exact inside.filled one (by simp [among]) item its
    · rcases List.mem_append.mp its with its | its
      · exact inside.filled (address, of, items) (by simp) item its
      · obtain rfl : item = value := by simpa using its
        exact is
    · exact inside.filled one (by simp [among]) item its
theorem Each.among {is : Ty → Value → Prop} {types : List Ty} {values : List Value} {of : Ty} (each : Each is types values) (same : ∀ type ∈ types, type = of) : ∀ item ∈ values, is of item := by
  induction each with
  | nil => simp
  | cons one _ ih =>
    intro item among
    rcases List.mem_cons.mp among with rfl | among
    · exact same _ (List.mem_cons_self ..) ▸ one
    · exact ih (fun type is => same type (List.mem_cons_of_mem _ is)) item among
/-- A constant made is kept. -/
theorem Inside.share {key : String} {of : Ty} {value : Value} (inside : Inside G variables world beside lists state) (single : (L.kept.map (·.1)).Nodup) (among : (key, of) ∈ L.kept) (is : G.is world (G.shown world (opened lists ++ beside) state.objects) of value) : Inside G variables world beside lists (state.share key value) :=
  ⟨⟨G.shares among inside.fine.good, fun key' of' among' value' there => by
    rw [State.share, lookup_replaced] at there
    split at there
    · next same => subst same; cases there; exact one_kind single among among' ▸ is
    · exact inside.fine.kept key' of' among' value' there⟩, inside.filled, inside.locals⟩
end Language.Forms.Typing
