/- A variable for each type of a block, before its cases are read over them. -/
import mapping
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

theorem _root_.Language.Forms.Calls.beside_so {program : Program} {key : String} {values : List Value} {held : List (Nat × Object)} {state : State} {gives gives' : List Term → List Object → Value → Prop} {caught : List (String × Value)}
    (h : Calls program key values state (ComesBeside world types s held state gives) caught) (so : ∀ types' objects value, Later (typedBy types) (typedBy types') → Sees ((s.by held).seen state.objects) objects → gives types' objects value → gives' types' objects value) : Calls program key values state (ComesBeside world types s held state gives') caught :=
  h.then (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', is, since, still, given⟩ := given
    exact ⟨types', objects', is, since, still, so _ _ _ since.extends since.sees given⟩)
/-- `hypothesis`, beside objects that change. -/
theorem Beside.supposes {held : List (Nat × Object)} {type : Term} {x : Value} (binder : String) {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) type x) (fits : Fit world types 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text binder, x] state (ComesBeside world types s held state fun types' objects value => ∃ id, typedBy types id = none ∧ Varies objects id value ∧ typedBy types' id = some type) :=
  h.goes fun places stands sees => (hypothesis_varies (s := s.with places) binder stands (hx.seen sees) fits).then (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', is, since, id, new, varies, -, known, -⟩ := given
    exact ⟨types', objects', is, since, id, new, varies, known⟩)
/-- Variables made since these types, one for each type of the block, of its header. -/
def Supplied (types : List Term) (block : WrittenBlock) (keys : List Int) (types' : List Term) : Prop :=
  keys.Nodup ∧ ∀ (place : Nat) key, keys[place]? = some key → typedBy types key = none ∧ ∃ type, block.types[place]? = some type ∧ typedBy types' key = some type.type
theorem Supplied.later {block : WrittenBlock} {keys : List Int} {types₁ types₂ : List Term} (h : Supplied types block keys types₁) (more : Later (typedBy types₁) (typedBy types₂)) : Supplied types block keys types₂ :=
  ⟨h.1, fun place key at_ => let ⟨new, type, is, known⟩ := h.2 place key at_; ⟨new, type, is, more known⟩⟩
/-- What is told of the variables so far. -/
def Standing (types : List Term) (block : WrittenBlock) (results : List Value) (types' : List Term) (objects : List Object) : Prop :=
  ∃ keys, results.length = keys.length ∧ (∀ (place : Nat) key, keys[place]? = some key → ∃ item, results[place]? = some item ∧ Varies objects key item) ∧ Supplied types block keys types'
theorem Standing.lasts {block : WrittenBlock} : Lasting (Standing types block) := fun more sees ⟨keys, long, each, stood⟩ =>
  ⟨keys, long, fun place key at_ => let ⟨item, is, varies⟩ := each place key at_; ⟨item, is, varies.seen sees⟩, stood.later more⟩
theorem variables_supposed {held : List (Nat × Object)} {block : WrittenBlock} {list : Value} {state : State} (h : Beside world types s held state.objects)
    (writes : Each ((s.by held).seen state.objects) (WritesType ((s.by held).seen state.objects)) block.types list) (fits : ∀ type ∈ block.types, Fit world types 0 type.type) :
    Calls exported (key% "map (list<BlockType>, (BlockType) -> Term) -> list<Term>") [list, .function (key% "λ (fn λ<Checker>, BlockType) -> Term" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [(variable% "c" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts", .object s.checker)]] state
      (Kept world types s held state (fun results types' objects => Standing types block results types' objects ∧ Sees ((s.by held).seen state.objects) objects) block.types.length) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := writes
  rw [← long]
  refine families_entered_kept (depth := 0) (fun results types' objects => Standing types block results types' objects ∧ Sees ((s.by held).seen state.objects) objects) (fun more sees is => ⟨Standing.lasts more sees is.1, Sees.then is.2 sees⟩) h listed ⟨⟨[], rfl, by simp, by simp, by simp⟩, fun there _ => there⟩ ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees ⟨⟨keys, count, varied, apart, stood⟩, -⟩
    have few : results.length < block.types.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    obtain ⟨other, at_other, address, name, x, cases_, rfl, there, hx, -⟩ := each results.length _ (List.getElem?_eq_getElem few)
    cases at_.symm.trans at_other
    have type_is := List.getElem?_eq_getElem few
    generalize block.types[results.length] = type at type_is hx
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    have there := sees there (by nofun)
    straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
    have fits1 : Fit world types1 0 type.type := by obtain ⟨_, rfl⟩ := grown; exact (fits type (List.mem_of_getElem? type_is)).later _
    ending Beside.supposes name (state := State.mk _ _ _ _) (by exact h1) (by exact hx.seen sees) (by exact fits1)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, id, new, varies, known⟩
    have more2 : Later (typedBy types1) (typedBy types2) := since2.extends
    have sees2 : Sees _ _ := since2.sees
    have unseen : typedBy types id = none := by
      rcases before : typedBy types id with _ | type
      · rfl
      · have known : typedBy types1 id = some type := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _ before
        rw [new] at known; cases known
    have fresh : ∀ key ∈ keys, key ≠ id := by
      rintro key among rfl
      obtain ⟨place, is⟩ := List.getElem?_of_mem among
      obtain ⟨-, _, -, is⟩ := stood place key is
      rw [new] at is; cases is
    refine ⟨types2, objects2, rfl, since2, h2, ⟨keys ++ [id], by simp [count], fun place key at_key => ?_, List.nodup_append.mpr ⟨apart, by simp, fun a in_ b in' => List.mem_singleton.mp in' ▸ fresh a in_⟩, fun place key at_key => ?_⟩, Sees.then sees sees2⟩
    all_goals
      rcases Nat.lt_or_ge place keys.length with low | high
      · rw [List.getElem?_append_left low] at at_key
        first
          | (obtain ⟨item, is, varies⟩ := varied place key at_key
             exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact is, varies.seen sees2⟩)
          | (obtain ⟨new, type, is, known⟩ := stood place key at_key
             exact ⟨new, type, is, more2 known⟩)
      · have low := (List.getElem?_eq_some_iff.mp at_key).1
        obtain rfl : place = keys.length := by simp at low; omega
        rw [List.getElem?_append_right (by omega)] at at_key
        obtain rfl : id = key := by simpa using at_key
        first
          | exact ⟨value, by simp [← count], varies⟩
          | exact ⟨unseen, type, by rw [← count]; exact type_is, known⟩
rests_on variables_supposed
end Language.Kernel
