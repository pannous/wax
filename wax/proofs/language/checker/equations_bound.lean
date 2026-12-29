/- Which functions may be bound once the equations of a shortcut are declared, and that this stays so in every larger world. -/
import statements_told
import shortcut_noted
import grounds
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world larger : World}

/-- What the checker declares and binds only adds to the world. -/
theorem World.Became.within {one two : World} {a b : Dependences} {before after : Int → Prop} (h : one.Became a before two b after) : one.Within two := by
  induction h with
  | same => exact .here
  | declares _ free _ _ _ _ _ ih | promises _ free _ _ _ _ _ ih => exact ih.then (World.with_within free)
  | block _ _ blocked _ ih => obtain ⟨_, _, -, rfl, ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, opens, -, -, -, -, opens', -⟩, -⟩ := blocked; exact ih.then (opens.within.then opens'.within)
  | quotients _ none_ _ opens _ _ _ ih => exact ih.then (opens.within.then (World.making_within ((World.grown_made).trans none_) _))
  | literals _ none_ bare _ _ _ _ _ _ _ ih => exact ih.then ⟨fun is => ⟨_, is, .inr rfl⟩, (·), (·), (·), (·), fun is => absurd (none_.symm.trans is) nofun, fun is => absurd (bare.symm.trans is) nofun, (·)⟩
  | counts _ none_ _ _ ih => exact ih.then ⟨fun is => ⟨_, is, .inr rfl⟩, (·), (·), fun is => absurd (none_.symm.trans is) nofun, (·), (·), (·), (·)⟩
  | signs _ none_ _ _ ih => exact ih.then ⟨fun is => ⟨_, is, .inr rfl⟩, (·), (·), (·), fun is => absurd (none_.symm.trans is) nofun, (·), (·), (·)⟩
  | binds _ _ _ _ ih => exact ih.then (World.binding_within _ _)
theorem World.States.within (within : world.Within larger) {statement : Term} (h : world.States statement) : larger.States statement := by
  obtain ⟨id, declared, is, bare, type⟩ := h
  obtain ⟨now, there, _⟩ := within.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) is
  exact ⟨id, _, there, bare, type⟩
theorem World.Chooses.within (within : world.Within larger) {no yes : Term} {split : Int} (h : world.Chooses no yes split) : larger.Chooses no yes split := by
  obtain ⟨at_no, at_yes, names, type, facts, a, b, is, rest⟩ := h
  exact ⟨at_no, at_yes, names, type, facts, a, b, within.known is nofun, rest⟩
theorem Wording.Of.within (within : world.Within larger) {x : Wording} {known : Shortcut → Term} {kind : Shortcut} (h : x.Of world known kind) : x.Of larger known kind where
  counting := within.counting h.counting
  equality := let ⟨block, is, equates⟩ := h.equality; ⟨block, within.block is, equates⟩
  split := h.split.within within
  signs is := within.signs (h.signs is)
  known one needs := let ⟨id, levels, is, bound⟩ := h.known one needs; ⟨id, levels, is, within.shortcut bound⟩
theorem World.Fixes.within (within : world.Within larger) {kind : Shortcut} {f rest : Int} (h : world.Fixes kind f rest) : larger.Fixes kind f rest :=
  let ⟨x, known, of, all⟩ := h; ⟨x, known, of.within within, fun statement among => (all statement among).within within⟩
theorem World.Binds.within (within : world.Within larger) {kind : Shortcut} {id : Int} (h : world.Binds id kind) : larger.Binds id kind := by
  cases kind <;> obtain ⟨other, is⟩ := h <;> exact ⟨other, is.within within⟩

/-- The equations name the function they fix, and those of a division the remainder's beside it. -/
theorem Wording.fixing_own (x : Wording) {known : Shortcut → Term} {f rest : Int} {kind : Shortcut} : (∃ statement ∈ x.fixing known (.constant f []) (.constant rest []) kind, (f, 0) ∈ statement.named) ∧
    (kind = .divide → ∃ statement ∈ x.fixing known (.constant f []) (.constant rest []) kind, (rest, 0) ∈ statement.named) := by
  constructor
  · cases kind <;> exact ⟨_, List.mem_cons_self, x.equal_names (.inl (by simp [Wording.call, Term.named]))⟩
  · rintro rfl
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), x.equal_names (.inl (by simp [Wording.call, Term.named]))⟩
/-- What a declared equation names is no missing name. -/
theorem World.States.apart (settled : world.Settled) {statement : Term} (h : world.States statement) {id : Int} {levels : Nat} (named : (id, levels) ∈ statement.named) : id ≠ 0 := by
  rintro rfl
  obtain ⟨_, declared, is, _, rfl⟩ := h
  obtain ⟨_, there⟩ := settled.types _ _ is _ named
  cases settled.whole.unnamed.symm.trans there

/-- The shortcuts that the functions of one definition are bound to. -/
def Shortcut.bound : Shortcut → List Shortcut
  | .divide => [.divide, .remainder]
  | kind => [kind]
theorem bound_kinds_is (kind : Shortcut) (state : State) : Calls exported (key% "bound_kinds (Shortcut) -> list<Shortcut>") [.case kind.named []] state
    (Right fun value after => value = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (kind.bound.map fun one => .case one.named [])] }) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have same := fun state post => (shortcuts_same kind .divide).calls state post
  cases kind <;> (simp only [Shortcut.named] at same; straight [Shortcut.named, Shortcut.bound, ↓same])
/-- Where all equations are declared, each function may be bound to its shortcut. -/
theorem bound_licensed (settled : world.Settled) {x : Wording} {known : Shortcut → Term} {kind : Shortcut} {ids : List Int} {f : Int} {rest : Term} (of : x.Of world known kind) (apart : kind ≠ .remainder) (first : ids[0]? = some f)
    (second : kind = .divide → (ids.map (Term.constant · []))[1]? = some rest) (declared : ∀ statement ∈ x.fixing known (.constant f []) rest kind, world.States statement) (constant : ∃ id, rest = .constant id []) :
    ∀ (place : Nat) one, kind.bound[place]? = some one → ∃ id, ids[place]? = some id ∧ id ≠ 0 ∧ world.Binds id one := by
  obtain ⟨r, rfl⟩ := constant
  obtain ⟨⟨statement, among, names⟩, beside⟩ := x.fixing_own (known := known) (f := f) (rest := r) (kind := kind)
  have fixes : world.Fixes kind f r := ⟨x, known, of, declared⟩
  have own := (declared statement among).apart settled names
  intro place one is
  match place with
  | 0 =>
    obtain rfl : one = kind := by cases kind <;> simpa [Shortcut.bound] using is.symm
    exact ⟨f, first, own, by cases one <;> first | exact absurd rfl apart | exact ⟨r, fixes⟩⟩
  | 1 =>
    cases kind <;> simp [Shortcut.bound] at is
    obtain rfl := is
    obtain ⟨statement, among, names⟩ := beside rfl
    have := second rfl
    rw [List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨r', at_, same⟩ := this
    cases same
    exact ⟨r, at_, (declared statement among).apart settled names, f, fixes⟩
  | _ + 2 => cases kind <;> exact absurd is nofun
rests_on bound_licensed
end Language.Kernel
