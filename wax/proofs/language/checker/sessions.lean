/- Calls of the kernel's functions, one after the other, by one who holds what they give and hands it on: whatever is called, and in whatever order, the environment
   that stands has come by licensed steps. The functions are those the kernel's own laws are made with: the makers of terms and declarations, `declared`,
   `inductive_declared`, `equality_declared`, `logic_declared` and all they call. -/
import laws_started
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {s : Setting} {places : List Nat} {state after now : State} {value : Value} {key : String} {takes : List Ty} {gives : Ty} {values : List Value} {held held' : List (Ty × Value)}

/-- What a caller writes by itself. -/
inductive CallerWrites : Ty → Value → Prop
  | int (n : Int) : CallerWrites .int (.int n)
  | natural (n : Nat) : CallerWrites .natural (.int n)
  | truth (t : Bool) : CallerWrites .truth (.truth t)
  | text (t : String) : CallerWrites .text (.text t)
  | missing {of : Ty} : CallerWrites (.optional of) .nothing
/-- What a caller hands to a function: what an earlier call gave it, or what it writes. -/
def Handed (held : List (Ty × Value)) (of : Ty) (value : Value) : Prop := (of, value) ∈ held ∨ CallerWrites of value

/-- The environment stands, each promise that waits is a word for a type, and each value the caller holds is of its type. -/
def Serves (s : Setting) (places : List Nat) (state : State) (held : List (Ty × Value)) : Prop :=
  ∃ theirs warm, Forms.Alike checker_constants theirs places state warm ∧ Fine environment_ground s [] warm.globals warm.objects ∧
    ∀ of value, (of, value) ∈ held → ∃ there, Like places value there ∧ environment_ground.is s (environment_ground.shown s [] warm.objects) of there
/-- Calls that each gave a value, one after the other. -/
inductive Session (start : State) (first : List (Ty × Value)) : State → List (Ty × Value) → Prop
  | start : Session start first start first
  | call {now after : State} {held : List (Ty × Value)} {key : String} {takes : List Ty} {gives : Ty} {values : List Value} {value : Value} : Session start first now held → Fulfils key takes gives → Typing.Each (Handed held) takes values →
      Runs exported now key values after (.value value) → Session start first after ((gives, value) :: held)

/-- A program's environment is one a caller may start with. -/
theorem LawsReady.serves {e : Value} (h : LawsReady s places state) (env : Like places e (.object s.r.record)) : Serves s places state [(.atom "Environment", e)] :=
  let ⟨theirs, warm, alike, _, fine⟩ := h
  ⟨theirs, warm, alike, fine, fun of value is => by cases List.mem_singleton.mp is; exact ⟨_, env, .atom .environment⟩⟩

/-- A call does the same whatever variables its caller holds. -/
theorem _root_.Language.Forms.Runs.unheld {program : Program} {before after : State} {key : String} {values : List Value} {outcome : Outcome} (runs : Runs program before key values after outcome) :
    Runs program { before with locals := [] } key values { after with locals := [] } outcome := by
  obtain ⟨deep, depth, body, last, ending, known, long, ran, is, rfl⟩ := runs
  exact ⟨deep, depth, body, last, ending, known, long, ran, is, rfl⟩
/-- One such call leaves an environment for the next. -/
theorem Serves.call (h : Serves s places state held) (offers : Fulfils key takes gives) (handed : Typing.Each (Handed held) takes values) (runs : Runs exported state key values after (.value value)) :
    ∃ (next : Setting) (more : List Nat), s.Grows next ∧ Serves next (places ++ more) after ((gives, value) :: held) := by
  obtain ⟨theirs, warm, alike, fine, each⟩ := h
  have others : ∃ others, AllLike places values others ∧ Typing.Each (environment_ground.is s (environment_ground.shown s [] warm.objects)) takes others := by
    clear runs offers
    induction handed with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons one _ ih =>
      obtain ⟨others, like, are⟩ := ih
      obtain ⟨other, like', is⟩ : ∃ there, Like places _ there ∧ environment_ground.is s (environment_ground.shown s [] warm.objects) _ there := by
        rcases one with one | one
        · exact each _ _ one
        · cases one with
          | int n => exact ⟨_, .int n, .int n⟩
          | natural n => exact ⟨_, .int n, .natural n⟩
          | truth t => exact ⟨_, .truth t, .truth t⟩
          | text t => exact ⟨_, .text t, .text t⟩
          | missing => exact ⟨_, .nothing, .missing⟩
      exact ⟨other :: others, .cons like' like, .cons is are⟩
  obtain ⟨others, like, are⟩ := others
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike like runs (by nofun)
  cases ends with | @value _ value' same =>
  obtain ⟨next, grows, sees, fine', is⟩ := offers.answers (world := warm.world) fine are runs'.unheld
  refine ⟨next, more, grows, theirs, _, alike', fine', fun of one among => ?_⟩
  rcases List.mem_cons.mp among with same_ | among
  · cases same_; exact ⟨_, same, is⟩
  · obtain ⟨there, like, was⟩ := each of one among
    exact ⟨there, like.on, Ground.is_later was grows sees⟩
rests_on Serves.call

/-- And so do any such calls, in any order. -/
theorem Serves.session (h : Serves s places state held) (calls : Session state held after held') : ∃ (next : Setting) (more : List Nat), s.Grows next ∧ Serves next (places ++ more) after held' := by
  induction calls with
  | start => exact ⟨s, [], .same, by rw [List.append_nil]; exact h⟩
  | call _ offers handed runs ih =>
    obtain ⟨between, more, grows, serves⟩ := ih
    obtain ⟨next, more', grows', serves⟩ := serves.call offers handed runs
    exact ⟨next, more ++ more', grows.then grows', by rw [← List.append_assoc]; exact serves⟩
rests_on Serves.session
/-- So a program that makes its environment, and has made none of the constants these functions keep, may call as it likes: the environment that stands then came from the empty world. -/
theorem session_came {made : State} {e : Value} (primed : Primed state) (unkept : NoneKept made.globals) (ends : Ends exported state (called% "Environment") made (.value e)) (calls : Session made [(.atom "Environment", e)] after held) :
    ∃ (next : Setting) (places : List Nat), next.world.Came next.all (fun _ => False) ∧ Serves next places after held := by
  obtain ⟨r, places, env, started⟩ := environment_started primed ends
  obtain ⟨next, more, grows, serves⟩ := ((laws_ready_first (s := ⟨World.empty, r, fun _ => none, fun _ => False⟩) started (fun _ => False.elim) unkept).serves env).session calls
  exact ⟨next, _, by have := grows.became; rw [grows.toFollows.none rfl] at this; exact this, serves⟩
rests_on session_came

/-! From the program's own start -/
/-- What the program's statements leave: the table of rows, and none of the constants the kernel makes at their first read. -/
structure Opened (state : State) : Prop where
  primed : Primed state
  unkept : NoneKept state.globals
/-- The statements past the runtime's own two. -/
abbrev opening : Form := exported.past 2
abbrev environmentKey : String := key% "environment_made () -> Environment"
/-- A new environment makes none of these constants. -/
theorem environment_called {made : State} {e : Value} (bare : state.locals = []) (runs : Runs exported state environmentKey [] made (.value e)) : Ends exported state (called% "Environment") made (.value e) ∧ made.globals = state.globals := by
  obtain ⟨locals, globals, objects, world⟩ := state
  cases bare
  obtain ⟨-, depth, body, last, ending, known, -, ran, is, rfl⟩ := runs
  obtain rfl : body = ⟨environmentKey, [], called% "Environment"⟩ := Option.some.inj (known.symm.trans (by rfl))
  have quick : ∃ objects' value, run exported 12 ⟨[], globals, objects, world⟩ (called% "Environment") = (⟨[], globals, objects', world⟩, .value value) := ⟨_, _, by rfl⟩
  obtain ⟨objects', value, quick⟩ := quick
  have quick : Ends exported ⟨[], globals, objects, world⟩ (called% "Environment") ⟨[], globals, objects', world⟩ (.value value) := ⟨by nofun, 12, quick⟩
  have slow : Ends exported ⟨[], globals, objects, world⟩ (called% "Environment") last ending := ⟨(by intro no; rw [no] at is; cases is), depth, ran⟩
  obtain ⟨rfl, rfl⟩ := ends_once slow quick
  cases is
  exact ⟨quick, rfl⟩
/-- One who has a program's statements run, asks it for an environment and calls as they like holds an environment that came from the empty world. -/
theorem session_opened {made : State} {e : Value} (opened : Opened state) (bare : state.locals = []) (runs : Runs exported state environmentKey [] made (.value e)) (calls : Session made [(.atom "Environment", e)] after held) :
    ∃ (next : Setting) (places : List Nat), next.world.Came next.all (fun _ => False) ∧ Serves next places after held :=
  let ⟨ends, same⟩ := environment_called bare runs; session_came opened.primed (same ▸ opened.unkept) ends calls
rests_on session_opened
end Language.Kernel
