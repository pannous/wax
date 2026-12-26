/- What a check keeps of its results and finds again, where the checker stands. -/
import standing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types : List Term} {s : Site}

/-- A result kept earlier, or nothing. -/
theorem remembered_comes (depth : Nat) {good : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} {of : Term} {x : Value} {state : State} (h : Stands world types s state.objects)
    (is : Remembers s.own state.objects good memory map places) (hx : Held (s.seen state.objects) of x) :
    Calls (checking depth) (key% "remembered (Memory, Term) -> Term?") [.object memory, x] state (Comes world types s state (Perhaps fun _ objects value => ∃ result, Held objects result value ∧ good of result)) := by
  refine (remembered_is depth state is (fun address own => h.checking.inside address (s.own_is.mp own)) hx).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨more, rfl, found⟩ := given
  refine ⟨types, _, rfl, h.beside more, found.imp id fun ⟨result, held, well⟩ => ⟨held.address, result, held, well⟩⟩

theorem Grown.after {state after : State} {places : List Nat} (grown : Grown state after places) : after = { state with objects := after.objects } := by
  obtain ⟨_, _, _, _⟩ := after
  obtain ⟨rfl, rfl, rfl, _⟩ := grown
  rfl
/-- What a term computes to, kept. -/
theorem head_kept (depth : Nat) {of result : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) of x) (hy : Held (s.seen state.objects) result y) (computes : Computes world types of result) :
    Calls (checking depth) (key% "remember (Memory, Term, Term) -> ø") [.object s.headsAt, x, y] state (Comes world types s state fun _ _ _ => True) := by
  refine (remember_is depth state h.checking.heads (fun address own => h.checking.inside address (s.own_is.mp own)) hx hy computes).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨grown, next⟩ := given
  have apart := h.checking.apart
  simp only [Site.owned, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at apart
  refine ⟨types, after.objects, grown.after, .of (more := []) h grown (fun _ => s.heads_owned) (by simp) ?_, trivial⟩
  have := h.checking.but [] (h.checking.still rfl grown fun _ => s.heads_owned) (.inl (by grind)) (.inl ⟨by grind, rfl⟩) (.inl (by grind)) (.inr (by simpa using next)) (.inl (by grind)) (.inl (by grind)) (.inl (by grind))
  simpa using this
/-- Two terms found equal, kept. -/
theorem equality_kept (depth : Nat) {of result : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) of x) (hy : Held (s.seen state.objects) result y) (equal : Equal world (typedBy types) of result) :
    Calls (checking depth) (key% "remember (Memory, Term, Term) -> ø") [.object s.equalitiesAt, x, y] state (Comes world types s state fun _ _ _ => True) := by
  refine (remember_is depth state h.checking.equalities (fun address own => h.checking.inside address (s.own_is.mp own)) hx hy equal).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨grown, next⟩ := given
  have apart := h.checking.apart
  simp only [Site.owned, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at apart
  refine ⟨types, after.objects, grown.after, .of (more := []) h grown (fun _ => s.equalities_owned) (by simp) ?_, trivial⟩
  have := h.checking.but [] (h.checking.still rfl grown fun _ => s.equalities_owned) (.inl (by grind)) (.inl ⟨by grind, rfl⟩) (.inl (by grind)) (.inl (by grind)) (.inr (by simpa using next)) (.inl (by grind)) (.inl (by grind))
  simpa using this
rests_on head_kept
rests_on equality_kept
end Language.Kernel
