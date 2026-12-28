/- What the typed functions call of the kernel's own: an environment goes on in a larger world, a checker is begun beside it and supposes variables. -/
import doors
import firing
import heading
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {signed : String → Signature → Prop} {kept_ : List (String × Ty)} {given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩} {apart : ∀ key of, (key, of) ∈ kept_ → ∀ other ∈ ground_keys, other ≠ key}
local notation "G" => ground signed kept_ given_signed apart
variable {s two : Setting} {beside beside' : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {values : List Value} {key : String}

/-- The environment with all that is beside it. -/
abbrev Setting.whole (s : Setting) (beside : List (Nat × Object)) : Roll := s.r.with (beside ++ s.r.beside)
/-- The same, where the lists are exact of what its declarations depend on, and no promise waits. -/
abbrev Setting.tells (s : Setting) (beside : List (Nat × Object)) : Roll := (s.whole beside).rooted s.world (fun _ => False) s.all
/-- An environment that went on in a larger world is good there. -/
theorem onward_good {larger : World} {waits : Int → Prop} {all : Dependences} {state after : State} (fine : Fine G s beside state.globals state.objects) (became : s.world.Became s.all (fun _ => False) larger all waits) (signs : larger.signs = s.world.signs) (upright : Upright larger (s.whole beside) waits all after)
    (goes : Goes larger ((s.whole beside).rooted larger waits all) state after) (calm : ∀ id, ¬ waits id := by simp [Unkept]) : s.Grows (s.on larger all) ∧ Sees ((G).shown s beside state.objects) ((G).shown (s.on larger all) beside after.objects) ∧ Fine G (s.on larger all) beside after.globals after.objects := by
  obtain rfl : waits = fun _ => False := funext fun id => eq_false (calm id)
  have grows : s.Grows (s.on larger all) := ⟨⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun is => ⟨_, _, is⟩⟩, became, signs⟩
  have sees : Sees ((G).shown s beside state.objects) ((G).shown (s.on larger all) beside after.objects) := by
    have this : Sees ((s.r.with (beside ++ s.r.beside)).seen state.objects) ((s.r.with (beside ++ s.r.beside)).seen after.objects) := goes.sees
    rw [← Setting.seen_is, ← Setting.seen_is] at this
    exact @this
  refine ⟨grows, sees, ?_⟩
  rw [goes.globals]
  exact fine.later (world' := (s.on larger all)) (goes.globals ▸ ⟨upright.settled, upright.counted, upright.enrolled, upright.equipped, upright.kept⟩) grows sees
/-- And leaves what its function gives. -/
theorem onward_left {larger : World} {waits : Int → Prop} {all : Dependences} {state after : State} {of : Ty} {value : Value} (fine : Fine G s beside state.globals state.objects) (became : s.world.Became s.all (fun _ => False) larger all waits) (signs : larger.signs = s.world.signs) (upright : Upright larger (s.whole beside) waits all after)
    (goes : Goes larger ((s.whole beside).rooted larger waits all) state after) (is : (G).is (s.on larger all) ((G).shown (s.on larger all) beside after.objects) of value) (calm : ∀ id, ¬ waits id := by simp [Unkept]) : Left G s beside state.objects after (.plain of) value :=
  let ⟨grows, sees, fine⟩ := onward_good fine became signs upright goes calm; ⟨s.on larger all, grows, sees, fine, is⟩
theorem good_upright {world : Host.World} (good : s.Good beside globals objects) : Upright s.world (s.whole beside) (fun _ => False) s.all ⟨[], globals, objects, world⟩ := ⟨good.settled, good.counted, good.enrolled, good.equipped, good.kept⟩

theorem environment_of {value : Value} (is : (G).is s objects (.atom "Environment") value) : value = .object s.r.record := by cases is with | atom is => exact is.environment_is
theorem named_id_door : Door G (key% "named_id (Environment, text) -> int?") [.atom "Environment", .text] (.plain (.optional .int)) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | _⟩⟩) runs
  obtain rfl := environment_of n
  obtain ⟨name, rfl⟩ := text_of a
  obtain ⟨rfl, is⟩ := Calls.finished (fun depth => named_id_is (r := s.tells beside) depth name _ (good_upright fine.good).enrolled) runs
  refine left_same fine rfl rfl ?_
  rcases is with rfl | ⟨n, rfl⟩
  · exact .missing
  · exact .present (.int n)
theorem named_door : Door G (key% "set (int, map<text, int>, text) -> ø") [.int, .atom "map", .text] (.plain .any) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  cases n with | int id =>
  cases a with | atom a =>
  obtain rfl := a.core_is
  obtain ⟨name, rfl⟩ := text_of b
  have good := good_upright (world := world) fine.good
  have goes := Calls.finished (fun depth => name_put (r := s.tells beside) depth (m := s.r.core) .core (.inr ⟨rfl, rfl⟩) id name _ (fun _ => trivial) good.enrolled) runs
  exact onward_left (state := ⟨[], globals, objects, world⟩) fine .same rfl (good.after good.settled good.counted goes) goes (.any _)

/-! ### Declarations -/

/-- What a record of these fields holds. -/
theorem record_of {word : String} {fields : List (String × Ty)} {value : Value} (is : (G).is s objects (.record word fields) value) :
    ∃ address held, value = .object address ∧ objects[address]? = some (.record word held) ∧ held.map (·.1) = fields.map (·.1) ∧ ∀ field of, (field, of) ∈ fields → ∃ value, held.lookup field = some value ∧ (G).is s objects of value := by
  cases is with | record read there names reads each => exact ⟨_, _, rfl, there, names, fun field of among => ⟨_, reads field of among, each field of among⟩⟩
/-- The parts of a record one by one. -/
theorem parts_of {word : String} {fields : List (String × Ty)} {value : Value} (single : (fields.map (·.1)).Nodup) (is : (G).is s objects (.record word fields) value) :
    ∃ address values, value = .object address ∧ objects[address]? = some (.record word ((fields.map (·.1)).zip values)) ∧ Typing.Each ((G).is s objects) (fields.map (·.2)) values := by
  obtain ⟨address, held, rfl, there, names, each⟩ := record_of is
  suffices ∀ (held : List (String × Value)), held.map (·.1) = fields.map (·.1) → (∀ field of, (field, of) ∈ fields → ∃ value, held.lookup field = some value ∧ (G).is s objects of value) → ∃ values, held = (fields.map (·.1)).zip values ∧ Typing.Each ((G).is s objects) (fields.map (·.2)) values by
    obtain ⟨values, rfl, all⟩ := this held names each
    exact ⟨address, values, rfl, there, all⟩
  clear there names each is
  induction fields with
  | nil => intro held names _; cases held with | nil => exact ⟨[], rfl, .nil⟩ | cons => cases names
  | cons one fields ih =>
    intro held names each
    cases held with
    | nil => cases names
    | cons first held =>
      obtain ⟨name, value⟩ := first
      simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨rfl, names⟩ := names
      rw [List.map_cons, List.nodup_cons] at single
      obtain ⟨value', at_, is⟩ := each one.1 one.2 (.head _)
      simp [List.lookup] at at_; subst at_
      obtain ⟨values, rfl, all⟩ := ih single.2 held names fun field of among => by
        obtain ⟨value, at_, is⟩ := each field of (.tail _ among)
        refine ⟨value, ?_, is⟩
        have other : (field == one.1) = false := by simpa using fun (same : field = one.1) => single.1 (same ▸ List.mem_map_of_mem among)
        simpa [List.lookup, other] using at_
      exact ⟨value :: values, rfl, .cons is all⟩
theorem names_of {value : Value} (is : (G).is s objects (.list .text) value) : ∃ names : List String, Items objects (names.map .text) value := all_of Value.text (fun _ is => text_of is) is
theorem declared_door : Door G (key% "declared (Environment, Declaration, bool) -> int") [.atom "Environment", .record "Declaration" [("name", .text), ("levels", .list .text), ("type", tTerm), ("kind", .atom "DeclarationKind")], .truth] (.plain .int) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  obtain rfl := environment_of n
  cases b with | truth core =>
  obtain ⟨address, _, rfl, there, _ | ⟨name, _ | ⟨levels, _ | ⟨type, _ | ⟨kind, _ | _⟩⟩⟩⟩⟩ := parts_of (by decide) a
  obtain ⟨word, rfl⟩ := text_of name
  obtain ⟨names, levels⟩ := names_of levels
  obtain ⟨type, held⟩ := term_of type
  have shown_is : (G).shown s beside objects = (s.whole beside).seen objects := Setting.seen_is
  have offers : ∃ declared law offered, Offers ((s.whole beside).seen objects) declared law offered (.object address) := by
    cases kind with | atom kind => 
    obtain ⟨term, value, which, rfl, among, is⟩ := kind.kind_is
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact ⟨⟨names, type, .value term⟩, false, some term, address, word, _, _, _, rfl, shown_is ▸ there, shown_is ▸ levels, shown_is ▸ held, .definition (shown_is ▸ is)⟩
    · exact ⟨⟨names, type, .value term⟩, true, some term, address, word, _, _, _, rfl, shown_is ▸ there, shown_is ▸ levels, shown_is ▸ held, .law (shown_is ▸ is)⟩
  obtain ⟨declared, law, offered, offers⟩ := offers
  obtain ⟨id, rfl, let_in, -, -, upright⟩ := declared_onward core (good_upright (world := world) fine.good) offers runs
  have goes := let_in.rooted
  have became := let_in.became offers
  obtain ⟨free, licensed, settled, -⟩ := let_in
  exact onward_left (state := ⟨[], globals, objects, world⟩) fine became rfl upright goes (.int id)

abbrev tCase : Ty := .record "WrittenCase" [("name", .text), ("type", tTerm)]
abbrev tType : Ty := .record "BlockType" [("name", .text), ("type", tTerm), ("cases", .list tCase)]
theorem each_of {of : Ty} {α : Type} {holds : α → Value → Prop} (one : ∀ value, (G).is s objects of value → ∃ a, holds a value) {value : Value} (is : (G).is s objects (.list of) value) : ∃ all : List α, Each objects holds all value := by
  cases is with
  | list there each =>
    rename_i address items
    have : ∃ all : List α, items.length = all.length ∧ ∀ (place : Nat) a, all[place]? = some a → ∃ item, items[place]? = some item ∧ holds a item := by
      clear there
      induction items with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons item items ih =>
        obtain ⟨a, held⟩ := one item (each item (.head _))
        obtain ⟨all, long, rest⟩ := ih fun item among => each item (.tail _ among)
        refine ⟨a :: all, by simp [long], fun place other is => ?_⟩
        cases place with
        | zero => simp at is; subst is; exact ⟨item, by simp, held⟩
        | succ place => simpa using rest place other (by simpa using is)
    obtain ⟨all, long, rest⟩ := this
    exact ⟨all, address, items, rfl, there, long, rest⟩
theorem case_of {value : Value} (is : (G).is s objects tCase value) : ∃ case, WritesCase objects case value := by
  obtain ⟨address, _, rfl, there, _ | ⟨name, _ | ⟨type, _ | _⟩⟩⟩ := parts_of (by decide) is
  obtain ⟨word, rfl⟩ := text_of name
  obtain ⟨type, held⟩ := term_of type
  exact ⟨type, address, word, _, rfl, there, held⟩
theorem type_of {value : Value} (is : (G).is s objects tType value) : ∃ type, WritesType objects type value := by
  obtain ⟨address, _, rfl, there, _ | ⟨name, _ | ⟨type, _ | ⟨cases_, _ | _⟩⟩⟩⟩ := parts_of (by decide) is
  obtain ⟨word, rfl⟩ := text_of name
  obtain ⟨type, held⟩ := term_of type
  obtain ⟨all, cases_⟩ := each_of (fun _ => case_of) cases_
  exact ⟨⟨type, all⟩, address, word, _, _, rfl, there, held, cases_⟩
theorem inductive_door : Door G (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.atom "Environment", .record "InductiveBlock" [("levels", .list .text), ("parameters", .natural), ("types", .list tType)], .truth] (.plain .any) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  obtain rfl := environment_of n
  cases b with | truth core =>
  obtain ⟨address, _, rfl, there, _ | ⟨levels, _ | ⟨parameters, _ | ⟨types, _ | _⟩⟩⟩⟩ := parts_of (by decide) a
  cases parameters with | natural parameters =>
  obtain ⟨names, named⟩ := names_of levels
  obtain ⟨types, each⟩ := each_of (fun _ => type_of) types
  have shown_is : (G).shown s beside objects = (s.whole beside).seen objects := Setting.seen_is
  rw [shown_is] at there named each
  have good := good_upright (world := world) fine.good
  obtain ⟨-, let_in⟩ := Calls.finished (fun depth => inductive_unawaited (r := s.tells beside) good.settled good.counted (fun _ => id) depth core good.enrolled ⟨good.equipped.rows, good.equipped.constants⟩ (written := ⟨parameters, types⟩) ⟨address, _, _, rfl, there, each⟩ ⟨address, _, rfl, there, rfl⟩ named) runs
  obtain ⟨added, larger, more, within, settled, counted, -, ⟨-, signs⟩, vacant, blocked, goes⟩ := let_in.settled good.settled good.counted
  exact onward_left (state := ⟨[], globals, objects, world⟩) fine (.block .same vacant blocked settled) signs (good.after settled counted goes) goes (.any _)
end
end Language.Kernel
