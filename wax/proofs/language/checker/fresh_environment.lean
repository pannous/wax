/- `Environment()`: a new environment tells of the world in which nothing is declared, from which the first statement may start. -/
import whole_environment
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Nothing is declared. -/
theorem World.empty_settled : World.empty.Settled := by
  constructor <;> first | (constructor <;> simp [World.empty, World.single]) | simp [World.empty, World.single]
theorem World.empty_counted : World.empty.Counted := by simp [World.Counted, World.empty]

open Lean Elab Term in
/-- `called% "word"`: the one call of a function of this name in `exported`, as it stands there. -/
elab "called% " word:str : term => do
  let titles ← exportedTitles
  let rec calls : Form → List Form
    | .call key forms => (if (titled titles key).startsWith (word.getString ++ " (") then [.call key forms] else []) ++ forms.flatMap calls
    | .share _ form | .set _ form => calls form
    | .block forms => forms.flatMap calls
    | _ => []
  let program ← exportedProgram
  match (program.statements ++ program.functions.map (·.body)).flatMap calls with
  | [form] => return toExpr form
  | found => throwError "{found.length} calls of {word}"

open Lean Elab Term in
/-- The key of that function. -/
elab "callee% " word:str : term => do
  let .call key _ ← unsafe Meta.evalExpr Form (mkConst ``Form) (← elabTerm (← `(called% $word)) none) | throwError "no call"
  return mkStrLit key

/-- Where a new environment's parts stand when `n` objects are there. -/
def Roll.new (n : Nat) : Roll where
  record := n + 40
  log := n
  taken := (n + 4, n + 1, n + 2, n + 3)
  ids := (n + 8, n + 5, n + 6, n + 7)
  outer := (n + 12, n + 9, n + 10, n + 11)
  core := (n + 16, n + 13, n + 14, n + 15)
  axioms := (n + 20, n + 17, n + 18, n + 19)
  heldAs := (n + 25, n + 22, n + 23, n + 24)
  courses := n + 26
  bridges := n + 21
  promised := (n + 30, n + 27, n + 28, n + 29)
  kept := n + 31
  called := (n + 35, n + 32, n + 33, n + 34)
  keeps := (· = fun _ => [])
theorem Roll.new_bounds {n address : Nat} {p : Part} (h : address ∈ (Roll.new n).places p) : n ≤ address ∧ address < n + 41 := by
  cases p <;> simp [Roll.places, Roll.new, spread] at h <;> omega
theorem Roll.new_single {n address : Nat} {p q : Part} (h : address ∈ (Roll.new n).places p) (g : address ∈ (Roll.new n).places q) : p = q := by
  cases p <;> cases q <;> simp [Roll.places, Roll.new, spread] at h g ⊢ <;> omega

/-- A new map's keys, values, slots and record, the first of them at `n`. -/
def new_map (kind : String) (n : Nat) : List Object := [.list [], .list [], .list [], .record kind [("keys", .object n), ("values", .object (n + 1)), ("slots", .object (n + 2))]]
/-- What a new environment adds to `n` objects. -/
def environment_objects (n : Nat) : List Object :=
  [.list []] ++ new_map "map<int, bool>" (n + 1) ++ new_map "map<text, int>" (n + 5) ++ new_map "map<text, int>" (n + 9) ++ new_map "map<text, int>" (n + 13) ++ new_map "map<int, list<int>>" (n + 17) ++ [.list []] ++
  new_map "map<int, int>" (n + 22) ++ [.list []] ++ new_map "map<int, bool>" (n + 27) ++ [.list []] ++ new_map "map<int, bool>" (n + 32) ++ new_map "map<int, list<int>>" (n + 36) ++
  [.record "Environment" [("log", .object n), ("taken_back", .object (n + 4)), ("ids", .object (n + 8)), ("outer", .object (n + 12)), ("core", .object (n + 16)), ("axioms", .object (n + 20)), ("numbers", .nothing), ("integers", .nothing),
    ("products", .nothing), ("literals", .nothing), ("bridges", .object (n + 21)), ("quotients", .nothing), ("held_as", .object (n + 25)), ("vouched", .function (key% "λ (fn λ, Declaration) -> bool") []),
    ("given", .function (key% "λ (fn λ, text, Term) -> bool") []), ("courses", .object (n + 26)), ("promised", .object (n + 30)), ("kept", .object (n + 31)), ("called", .object (n + 35)), ("law_heads", .object (n + 39)), ("laws_read", .int 0)]]

/-- The four objects of a map are among a new environment's. -/
macro "stands" : tactic => `(tactic| (intro j low; match j, low with | 0, _ | 1, _ | 2, _ | 3, _ => simp [environment_objects, new_map]))
theorem environment_enrolled (objects : List Object) : Enrolled World.empty (Roll.new objects.length) (objects ++ environment_objects objects.length) := by
  have fresh : ∀ k, (objects ++ environment_objects objects.length)[objects.length + k]? = (environment_objects objects.length)[k]? := fun k => by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have empty : ∀ {κ : Type} [Keyed κ] (kind : String) k, (∀ j < 4, (environment_objects objects.length)[k + j]? = (new_map kind (objects.length + k))[j]?) →
      MapOf (κ := κ) kind (objects ++ environment_objects objects.length) [] [] (objects.length + (k + 3)) (objects.length + k, objects.length + (k + 1), objects.length + (k + 2)) := by
    intro κ _ kind k all
    exact ⟨by rw [fresh, all 3 (by omega)]; rfl, by rw [fresh]; exact all 0 (by omega), by rw [fresh, all 1 (by omega)]; rfl, ⟨[], Slots.none, by rw [fresh, all 2 (by omega)]; rfl⟩, by simp, by simp, by simp, rfl⟩
  refine ⟨fun _ _ _ => Roll.new_single, fun p address among => ?_, fun p => ?_⟩
  · have := Roll.new_bounds among
    simp [environment_objects, new_map]; omega
  cases p with
  | record =>
    refine ⟨_, (fresh 40).trans (by simp [environment_objects, new_map]; rfl), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, .inl ⟨rfl, rfl⟩, ?_⟩⟩
    · exact ⟨.nothing, .nothing, .nothing, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .nothing, rfl, .inl ⟨rfl, rfl⟩, nofun, fun _ => rfl⟩
    · exact ⟨_, rfl, by rfl, fun value => by word_does []⟩
  | counts | beside => exact ⟨by simp [Roll.new], fun _ none_ => absurd none_ (by simp [Roll.new])⟩
  | log => exact ⟨[], (fresh 0).trans (by simp [environment_objects, new_map]), by simp, by simp [World.empty], by simp [World.empty], rfl⟩
  | kept => exact ⟨[], (fresh 31).trans (by simp [environment_objects, new_map])⟩
  | courses => exact ⟨[], (fresh 26).trans (by simp [environment_objects, new_map])⟩
  | bridges => exact ⟨[], (fresh 21).trans (by simp [environment_objects, new_map])⟩
  | promised => exact ⟨[], [], empty _ 27 (by stands), by simp⟩
  | ids => exact ⟨[], [], empty _ 5 (by stands), by simp, fun _ _ is => by obtain ⟨_, is, _⟩ := is; cases is⟩
  | outer => exact ⟨[], [], empty _ 9 (by stands), by simp, fun _ _ is => by obtain ⟨_, is, _⟩ := is; cases is⟩
  | core => exact ⟨[], [], empty _ 13 (by stands), by simp, fun _ _ is => by obtain ⟨_, is, _⟩ := is; cases is⟩
  | axioms => exact ⟨fun _ => [], ⟨[], [], empty _ 17 (by stands), fun _ => .inl ⟨by simp, rfl⟩⟩, rfl⟩
  | taken => exact ⟨[], [], empty _ 1 (by stands)⟩
  | called => exact ⟨[], [], empty _ 32 (by stands)⟩
  | heldAs => exact ⟨[], [], empty _ 22 (by stands)⟩

/-- The class's own function makes one record of what it is given. -/
theorem environment_made (state : State) (a b c d e f g h i j k l m n o p q r s t u : Value) : Calls exported (callee% "Environment") [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u] state (Right fun value after => value = .object state.objects.length ∧
    after = { state with objects := state.objects ++ [.record "Environment" [("log", a), ("taken_back", b), ("ids", c), ("outer", d), ("core", e), ("axioms", f), ("numbers", g), ("integers", h), ("products", i), ("literals", j), ("bridges", k), ("quotients", l), ("held_as", m),
      ("vouched", n), ("given", o), ("courses", p), ("promised", q), ("kept", r), ("called", s), ("law_heads", t), ("laws_read", u)]] }) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
rests_on environment_made
theorem environment_new_sees (objects : List Object) : Sees ((Roll.new objects.length).seen objects) ((Roll.new objects.length).seen (objects ++ environment_objects objects.length)) := hide_kept (Sees.more _)
/-- The form `Environment()` gives a new environment of the empty world, beside all that was there. -/
theorem environment_new (state : State) (equipped : Equipped (Roll.new state.objects.length) state.globals state.objects) (kept : ListsKept ((Roll.new state.objects.length).seen state.objects) state.globals) :
    does exported (called% "Environment") state (Right fun value after => value = .object (Roll.new state.objects.length).record ∧ Upright World.empty (Roll.new state.objects.length) (fun _ => False) (fun _ => none) after ∧
      after = { state with objects := state.objects ++ environment_objects state.objects.length }) := by
  have goes : Upright World.empty (Roll.new state.objects.length) (fun _ => False) (fun _ => none) { state with objects := state.objects ++ environment_objects state.objects.length } :=
    have sees : Sees ((Roll.new state.objects.length).seen state.objects) ((Roll.new state.objects.length).seen (state.objects ++ environment_objects state.objects.length)) := environment_new_sees state.objects
    ⟨World.empty_settled, World.empty_counted, (Enrolled.fits (r := { Roll.new state.objects.length with means := fun name _ => False → Promisable name }) (means := (Roll.new state.objects.length).means) (environment_enrolled _) fun _ _ _ _ is => is.elim).known fun _ is => is ▸ Rooted.start fun _ => rfl, ⟨equipped.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, equipped.constants.seen sees⟩, kept.seen sees⟩
  straight []
  refine (environment_made _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).so ?_
  rintro _ _ ⟨rfl, rfl⟩
  have same : ∀ objects, objects = state.objects ++ environment_objects state.objects.length → Upright World.empty (Roll.new state.objects.length) (fun _ => False) (fun _ => none) (State.mk state.locals state.globals objects state.world) ∧
      State.mk state.locals state.globals objects state.world = { state with objects := state.objects ++ environment_objects state.objects.length } := by rintro _ rfl; exact ⟨goes, rfl⟩
  refine ⟨by simp [Roll.new], same _ ?_⟩
  simp [environment_objects, new_map]
rests_on environment_new
end Language.Kernel
