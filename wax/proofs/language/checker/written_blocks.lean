/- The makers of a written block, among objects some of which are the environment's own. -/
import enlarged
import unwinding
import equality_told
import denoting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {own : Nat → Bool} {state : State}

/-- A new object is not of the environment's own. -/
theorem Old.new {objects : List Object} (old : Old own objects) {address : Nat} (high : objects.length ≤ address) : own address = false := Bool.eq_false_iff.mpr fun is => absurd (old _ is) (by omega)
/-- An object just made is shown. -/
theorem Old.last {objects : List Object} {object : Object} (old : Old own objects) : (hide own (objects ++ [object]))[objects.length]? = some object := shown_at List.getElem?_concat_length (old.new (Nat.le_refl _))
/-- What is made of what is shown is shown. -/
theorem Makes.shown {key : String} {values : List Value} {term : Term} (h : Makes key values (state.hiding own) term) (old : Old own state.objects) (room : exported.room = .endless := by rfl) : Calls exported key values state (Adds own state (Held · term)) :=
  Calls.adds (Calls.among h (fun sees held => held.seen sees) old room)
theorem universe_shown (level : Level) (old : Old own state.objects) : Calls exported (key% "universe (Level) -> Term") [level.held] state (Adds own state (Held · (.sort level))) := (universe_made level _).shown old
theorem bound_shown (index : Nat) (old : Old own state.objects) : Calls exported (key% "bound (int) -> Term") [.int index] state (Adds own state (Held · (.bound index))) := (bound_made index _).shown old
theorem pi_shown {domain body : Term} {x y : Value} (binder : String) (old : Old own state.objects) (hx : Held (hide own state.objects) domain x) (hy : Held (hide own state.objects) body y) :
    Calls exported (key% "pi (text, Term, Term) -> Term") [.text binder, x, y] state (Adds own state (Held · (.pi domain body))) := (pi_made binder _ hx hy).shown old
theorem case_shown {type : Term} {x : Value} (name : String) (old : Old own state.objects) (hx : Held (hide own state.objects) type x) :
    Calls exported (key% "WrittenCase (text, Term) -> WrittenCase") [.text name, x] state (Adds own state (WritesCase · type)) :=
  (case_made _ _ _ _).mpr ⟨[_], rfl, _, name, x, rfl, old.last, hx.seen (hides_more _)⟩
/-- A block of one type over nothing, as the kernel writes one. -/
theorem lone_block_shown {type : Term} {cases_ : List Term} {objects : List Object} {name : String} {x list : Value} {levels : Nat} (old : Old own objects) (hx : Held (hide own objects) type x) (listed : Each (hide own objects) (WritesCase (hide own objects)) cases_ list)
    (levels_there : (hide own objects)[levels]? = some (.list [])) : 
    Writes (hide own (objects ++ [.record "BlockType" [("name", .text name), ("type", x), ("cases", list)]] ++ [.list [.object objects.length]] ++ [.record "InductiveBlock" [("levels", .object levels), ("parameters", .int 0), ("types", .object (objects.length + 1))]]))
      ⟨0, [⟨type, cases_⟩]⟩ (.object (objects.length + 2)) := by
  have old1 := old.more (more := [Object.record "BlockType" [("name", .text name), ("type", x), ("cases", list)]])
  have old2 := old1.more (more := [Object.list [.object objects.length]])
  have one := old.last (object := .record "BlockType" [("name", .text name), ("type", x), ("cases", list)])
  have two := old1.last (object := .list [.object objects.length])
  refine ⟨_, _, _, rfl, by have := old2.last (object := .record "InductiveBlock" [("levels", .object levels), ("parameters", .int 0), ("types", .object (objects.length + 1))]); simpa using this, _, [.object objects.length], rfl, hides_more _ (by simpa using two) (by nofun), rfl, fun place _ is => ?_⟩
  cases place with
  | succ => cases is
  | zero =>
    cases is
    exact ⟨_, rfl, _, name, x, list, rfl, hides_more _ (hides_more _ one (by nofun)) (by nofun), ((hx.seen (hides_more _)).seen (hides_more _)).seen (hides_more _),
      ((listed.seen (hides_more _) fun _ _ => WritesCase.seen (hides_more _)).seen (hides_more _) fun _ _ => WritesCase.seen (hides_more _)).seen (hides_more _) fun _ _ => WritesCase.seen (hides_more _)⟩
theorem each_two {α : Type} {holds : α → Value → Prop} {objects : List Object} {address : Nat} {one two : α} {a b : Value} (there : objects[address]? = some (.list [a, b])) (ha : holds one a) (hb : holds two b) : Each objects holds [one, two] (.object address) :=
  ⟨address, _, rfl, there, rfl, fun place _ is => match place, is with
    | 0, rfl => ⟨a, rfl, ha⟩
    | 1, rfl => ⟨b, rfl, hb⟩⟩
rests_on lone_block_shown
rests_on case_shown
end Language.Kernel
