/- What is typed keeps its promise, whatever the depth of its run. -/
import typed_steps
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {L : Lexicon} {World : Type} {G : Ground L World} {program : Program}

theorem step (typed : Typed G program) {depth : Nat} (hold : ∀ less, less ≤ depth → Hold G program less) : Hold G program (depth + 1) := by
  intro variables gives kind form types single world beside lists state inside
  have now : Hold G program depth := hold depth (Nat.le_refl _)
  have sees : Sees (G.shown world (opened lists ++ beside) state.objects) state.objects := State.hiding_sees (state := state)
  have promise : ∀ {key : String} {signature : Signature}, L.signed key signature → ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧ Answers G program depth function signature := by
    intro key signature signed
    obtain ⟨function, there, long, answer | ⟨variables, single, within, body⟩⟩ := typed.signed key signature signed
    · exact ⟨function, there, long, answer depth⟩
    · exact ⟨function, there, long, answers hold single within body⟩
  induction types using Types.rec (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True) with
  | number => exact inside.here (.int _)
  | natural => exact inside.here (.natural _)
  | truth => exact inside.here (.truth _)
  | text => exact inside.here (.text _)
  | nothing => exact inside.here .missing
  | leave | again => exact ⟨world, lists, .same, inside⟩
  | @name key of among =>
    rw [run.eq_def]; dsimp only
    cases is : state.read key with
    | none => trivial
    | some value => exact inside.here (inside.locals _ _ among value is)
  | widens _ sub ih =>
    generalize run program (depth + 1) state _ = result at ih ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value => obtain ⟨w, l, later, inside', is⟩ := ih; exact ⟨w, l, later, inside', is.widens sub⟩
    | _ => exact Comes.passes ih (by nofun)
  | closes _ ih =>
    generalize run program (depth + 1) state _ = result at ih ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value => exact Done.closes ih
    | _ => exact Comes.passes ih (by nofun)
  | @block forms types all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state forms = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h; exact ⟨w, l, later, inside', last_is each (.any _)⟩
    · exact h _
  | @set key form kind among one =>
    rw [run.eq_def]; dsimp only
    have h := now one single inside
    generalize run program depth state form = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value => exact Done.takes single among h
    | _ => exact Comes.passes h (by nofun)
  | @call key given result arguments signed all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state arguments = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h
      obtain ⟨function, there, long, answer⟩ := promise signed
      dsimp only
      rw [there]; dsimp only
      rw [ite_eq_left (by rw [long]; exact each.length)]
      exact (answer.comes inside' (held := []) (by simp) each).since later
    · exact h _
  | @adds key list of item adds among one =>
    rw [run.eq_def]; dsimp only
    obtain ⟨xs, x, apart, there⟩ := adds
    match depth, hold with
    | 0, _ => trivial
    | depth + 1, hold =>
      unfold runAll
      rw [run.eq_def program (depth + 1) _ (.name list)]; dsimp only
      cases is : state.read list with
      | none => trivial
      | some value =>
        obtain ⟨address, items, rfl, at_⟩ := inside.locals _ _ among value is
        dsimp only
        unfold runAll
        have h := hold (depth + 1) (Nat.le_refl _) one single inside
        generalize run program (depth + 1) state item = result at h ⊢
        obtain ⟨after, ending⟩ := result
        cases ending with
        | value value =>
          obtain ⟨w, l, later, inside', is'⟩ := h
          obtain ⟨items', at'⟩ := later.lists _ _ _ at_
          have added := inside'.adds at' is'
          simp only [runAll, there, List.length_cons, List.length_nil, if_true]
          rw [run.eq_def]; dsimp only
          match depth with
          | 0 => trivial
          | depth + 1 =>
            have other : (x == xs) = false := by simpa using fun same : x = xs => apart same.symm
            simp only [runAll, run, State.read, List.zip_cons_cons, List.zip_nil_right, List.lookup_cons, beq_self_eq_true, other, operate_whole typed.room, State.operate]
            rw [show State.items { after with locals := [(xs, Value.object address), (x, value)] } address = some items' from added.1]
            exact Done.since later added.2
        | _ => exact Comes.passes h (by nofun)
  | @choose condition yes no kind asked first second =>
    rw [run.eq_def]; dsimp only
    have h := now asked single inside
    generalize run program depth state condition = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      cases is with | truth t =>
      cases t
      · exact (now second single inside').since later
      · exact (now first single inside').since later
    | _ => exact Comes.passes h (by nofun)
  | @loop condition body of asked round =>
    rw [run.eq_def]; dsimp only
    have h := now asked single inside
    generalize run program depth state condition = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      cases is with | truth t =>
      cases t
      · exact ⟨w, l, later, inside', .any _⟩
      · have h := now round single inside'
        dsimp only
        generalize run program depth after body = result at h ⊢
        obtain ⟨after', ending⟩ := result
        cases ending with
        | value => obtain ⟨w', l', later', inside'', _⟩ := h; exact (now (.loop asked round) single inside'').since (later.then later')
        | next => obtain ⟨w', l', later', inside''⟩ := h; exact (now (.loop asked round) single inside'').since (later.then later')
        | left => obtain ⟨w', l', later', inside''⟩ := h; exact ⟨w', l', later.then later', inside'', .any _⟩
        | _ => exact (Comes.passes h (by nofun)).since later
    | _ => exact Comes.passes h (by nofun)
  | @count key limit body of among bound asked round =>
    rw [run.eq_def]; dsimp only
    have h := now asked single inside
    generalize run program depth state limit = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      cases is with | int n =>
      dsimp only
      split
      · have start : Inside G variables w beside l (after.counting key n) := (inside'.write single bound (.int n)).write single among (.int 0)
        exact (now (.loop (.prim (.test (by simp)) (.cons (.name among) (.cons (.name bound) .nil))) (.block (.cons (.set among (.prim (.int (by simp)) (.cons (.name among) (.cons .number .nil)))) (.cons round .nil)))) single start).since later
      · trivial
    | _ => exact Comes.passes h (by nofun)
  | @give form of one =>
    rw [run.eq_def]; dsimp only
    have h := now one single inside
    generalize run program depth state form = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value => exact h
    | _ => exact Comes.passes h (by nofun)
  | @prim name given result arguments is all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state arguments = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h
      dsimp only; rw [operate_whole typed.room]
      exact (is.comes inside' each).since later
    · exact h _
  | @case word name types parts builds all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state parts = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h; exact ⟨w, l, later, inside', .atom (G.builds builds each)⟩
    · exact h _
  | @record word fields types parts names all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state parts = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h
      obtain ⟨later', made⟩ := inside'.makes [.record word (fields.zip values)]
      refine ⟨w, l, later.then later', made, Is.made names (each.imp fun _ _ is => Ground.is_later is later'.grows later'.sees) ?_⟩
      have free : (G.own w after.objects.length || (opened l ++ beside).any (·.1 == after.objects.length)) = false := by
        cases is : (G.own w after.objects.length || (opened l ++ beside).any (·.1 == after.objects.length)) with
        | false => rfl
        | true => exact absurd (G.low inside'.fine.good is) (Nat.lt_irrefl _)
      simp only [Bool.or_eq_false_iff] at free
      exact Ground.shown_there (by simp) free.1 free.2
    · exact h _
  | @get subject field word fields of one among =>
    rw [run.eq_def]; dsimp only
    have h := now one single inside
    generalize run program depth state subject = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      cases is with | @record _ _ address held read there _ reads all =>
      have at_ : after.objects[address]? = some (.record word held) := State.hiding_sees (state := after) there (by nofun)
      simp only [State.part, at_, Option.bind_some, Object.fields, reads field of among]
      exact ⟨w, l, later, inside', all field of among⟩
    | _ => exact Comes.passes h (by nofun)
  | @part subject field name of one is_part =>
    rw [run.eq_def]; dsimp only
    have h := now one single inside
    generalize run program depth state subject = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      cases is with | atom is =>
      dsimp only
      cases found : after.part field value with
      | none => trivial
      | some part => exact ⟨w, l, later, inside', G.part inside'.fine.good is_part is fun locals world' => found⟩
    | _ => exact Comes.passes h (by nofun)
  | @fits subject of patterns results kind one arms covers =>
    rw [run.eq_def]; dsimp only
    have h := now one single inside
    generalize run program depth state subject = result at h ⊢
    obtain ⟨after, ending⟩ := result
    cases ending with
    | value value =>
      obtain ⟨w, l, later, inside', is⟩ := h
      dsimp only
      cases found : chosen patterns results value with
      | none =>
        rcases covers.none arms.long is found with rfl | ⟨other, rfl⟩
        · exact ⟨w, l, later, inside', .any _⟩
        · exact ⟨w, l, later, inside', .missing⟩
      | some both =>
        obtain ⟨held, result⟩ := both
        obtain ⟨pattern, holds, asks, fits, within, typed'⟩ := arms.chosen found
        obtain ⟨inside'', same⟩ := inside'.hold single within (asks.holds is fits)
        exact (now typed' single inside'').since (by rw [same]; exact later)
    | _ => exact Comes.passes h (by nofun)
  | @listed items of types all same =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single all inside
    generalize runAll (run program depth) state items = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h
      obtain ⟨later', made⟩ := inside'.opens values
      exact ⟨w, l, _, values, rfl, later.then later', made, fun item among => Ground.is_later (each.among same item among) later'.grows later'.sees⟩
    · exact h _
  | @function key held given result signed within =>
    rw [run.eq_def]; dsimp only
    cases found : (held.map (·.1)).mapM state.read with
    | none => trivial
    | some values =>
      have all : ∀ name value, ((held.map (·.1)).zip values).lookup name = some value → ∃ of, held.lookup name = some of ∧ (name, of) ∈ held ∧ G.is world (G.shown world (opened lists ++ beside) state.objects) of value := by
        intro name value there
        obtain ⟨among, is⟩ := held_read found name value there
        obtain ⟨of, at_, among⟩ := lookup_there among
        exact ⟨of, at_, among, inside.locals _ _ (within _ among) value is⟩
      refine inside.here (.function (fun name => (held.lookup name).getD .any) signed (fun name value there => ?_) fun name value there => ?_)
      · obtain ⟨of, at_, among, _⟩ := all name value there; simpa [at_] using among
      · obtain ⟨of, at_, _, is⟩ := all name value there; simpa [at_] using is
  | @apply function arguments given result one all =>
    rw [run.eq_def]; dsimp only
    have h := all_hold now single (.cons one all) inside
    generalize runAll (run program depth) state (function :: arguments) = result at h ⊢
    obtain ⟨after, values | ending⟩ := result
    · obtain ⟨w, l, later, inside', each⟩ := h
      cases each with | cons is each =>
      cases is with | function types signed among all =>
      obtain ⟨function, there, long, answer⟩ := promise signed
      dsimp only
      rw [there]; dsimp only
      rw [ite_eq_left (by rw [long]; exact each.length)]
      exact (answer.comes inside' (fun name value is => ⟨_, among name value is, all name value is⟩) each).since later
    · exact h _
  | @kept key form of among one =>
    rw [run.eq_def]; dsimp only
    cases found : state.globals.lookup key with
    | some value => exact inside.here (inside.fine.kept _ _ among value found)
    | none =>
      have h := now one single inside
      dsimp only
      generalize run program depth state form = result at h ⊢
      obtain ⟨after, ending⟩ := result
      cases ending with
      | value => obtain ⟨w, l, later, inside', is⟩ := h; exact ⟨w, l, later, inside'.share typed.kept among is, is⟩
      | _ => exact Comes.passes h (by nofun)
  | _ => intros; exact True.intro

/-- What is typed does as its type says. -/
theorem holds (typed : Typed G program) (depth : Nat) : Hold G program depth := by
  induction depth using Nat.strongRecOn with
  | ind depth ih => match depth with
    | 0 => intro variables gives kind form types single world beside lists state inside; exact trivial
    | depth + 1 => exact @step _ _ _ _ typed depth fun less small => ih less (Nat.lt_succ_of_le small)
/-- Every function of the lexicon keeps the promise of its signature. -/
theorem kept_promise (typed : Typed G program) {key : String} {signature : Signature} (signed : L.signed key signature) (depth : Nat) : ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧ Answers G program depth function signature := by
  obtain ⟨function, there, long, answer | ⟨variables, single, within, body⟩⟩ := typed.signed key signature signed
  · exact ⟨function, there, long, answer depth⟩
  · exact ⟨function, there, long, answers (fun less _ => holds typed less) single within body⟩
#print axioms kept_promise
end Language.Forms.Typing
