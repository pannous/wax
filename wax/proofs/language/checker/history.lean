/- How the declared world comes about, step by step, each as the rules allow. No code is meant here: what is proven of every such world holds
   of whatever the kernel has let in. -/
import licensed_block
import quotients_noted
import bound_shortcuts
import shortcut_noted
import rooted
namespace Language.Kernel
open Language.Forms

/-- What a constant declared by itself computes by: nothing where it is only supposed, the value it was given, nothing where that is kept to itself, or the joining and the comparing of texts. -/
inductive Kind.By : Kind → Bool → Option Term → Prop
  | supposed : Kind.By .postulate false none
  | value (is : Term) (law : Bool) : Kind.By (.value is) law (some is)
  | opaque (is : Term) : Kind.By .opaque false (some is)
  | texts (operation : Texts) : Kind.By (.texts operation) false none
theorem Offered.by {objects : List Object} {kind : Value} {is : Kind} {law : Bool} {offered : Option Term} (h : Offered objects kind is law offered) : is.By law offered := by
  cases h <;> constructor
/-- Types declared together, and the recursors made for them: both licensed, both under ids that were free: a case and a recursor new, a type new or in the place of its promise. -/
def World.Blocked (world : World) (names : List String) (written : WrittenBlock) (added recursors : List (Int × Entry)) : Prop :=
  ∃ (ids recursor_ids : List Int) (types : List Term) (nesting : Nesting) (made plain : List WrittenType) (frame : Frame) (found : List (List CaseFound)) (taken : Taken) (told : List (Term × Recursor)),
    ids.length = written.first written.types.length ∧ Inducted world names written types nesting made plain frame found taken ∧ added = written.added names ids frame.indices found taken.plain ∧
    world.Opens added ∧ (world.grown added).Settled ∧
    Recursed (world.grown added) (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found (recursor_levels taken.anywhere names) recursor_ids told ∧
    recursor_ids.length = told.length ∧ recursors = recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))) ∧ (world.grown added).Opens recursors ∧
    (∀ one ∈ added, one.2.2 = none → world.declared one.1 = none) ∧ ∀ id ∈ recursor_ids, (world.grown added).declared id = none
/-- The two truths: the cases of a type of no more than these, neither of which holds anything. -/
def World.Truths (world : World) (yes no : Term) : Prop := ∃ truth one two indices plain, yes = .constant one [] ∧ no = .constant two [] ∧
  (world.block truth = some ⟨[], 0, [⟨truth, indices, [⟨one, 0, .constant truth []⟩, ⟨two, 0, .constant truth []⟩]⟩], plain⟩ ∨ world.block truth = some ⟨[], 0, [⟨truth, indices, [⟨two, 0, .constant truth []⟩, ⟨one, 0, .constant truth []⟩]⟩], plain⟩)

/-- Types declared together have joined the world and what its declarations name, and so have the recursors made for them: where they keep promises, nothing they name comes back to one of those. -/
def Dependences.Blocked (all : Dependences) (world : World) (names : List String) (written : WrittenBlock) (added : List (Int × Entry)) (larger : World) (more : Dependences) : Prop :=
  ∃ recursors between, all.Apart world written.Rests added ∧ larger = (world.grown added).grown recursors ∧ world.Blocked names written added recursors ∧ all.Joined world written.Rests added between ∧ between.Joined (world.grown added) Entry.Rests recursors more
/-- A world as the rules let it come of a first one, one step after the other. Beside each stands what its declarations name, in their values too where those are kept to themselves, and which of them are promises whose declarations may still come: only one of those is ever declared again. -/
inductive World.Became (first : World) (before : Dependences) (promised : Int → Prop) : World → Dependences → (Int → Prop) → Prop
  | same : first.Became before promised first before promised
  /-- one declaration by itself; where it keeps a promise, nothing it names comes back to it -/
  | declares {world : World} {all : Dependences} {waits : Int → Prop} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : first.Became before promised world all waits → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind.By law offered → Licensed world .none declared law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled → first.Became before promised (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) (fun other => waits other ∧ other ≠ id)
  /-- a promise: what will be declared is supposed until then, and rests on itself -/
  | promises {world : World} {all : Dependences} {waits : Int → Prop} {id : Int} {declared : Declared} : first.Became before promised world all waits → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind = .postulate → Licensed world .none declared false none →
      (∀ used, declared.type.uses used → ¬ all.Reaches used id) → (world.with id declared).Settled → first.Became before promised (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id)
  | block {world larger : World} {all more : Dependences} {waits : Int → Prop} {names : List String} {written : WrittenBlock} {added : List (Int × Entry)} : first.Became before promised world all waits → world.Vacant waits added → all.Blocked world names written added larger more → larger.Settled →
      first.Became before promised larger more (Unkept waits added)
  /-- the quotients, which are never promised -/
  | quotients {world : World} {all more : Dependences} {waits : Int → Prop} {equality quotient maker lifter inducter : Int} : first.Became before promised world all waits → world.made = none → (∃ block, world.block equality = some block ∧ block.Equates equality) →
      world.Opens (Quotients.parts equality quotient maker lifter inducter) → world.Fresh (Quotients.parts equality quotient maker lifter inducter) → all.Joined world Entry.Rests (Quotients.parts equality quotient maker lifter inducter) more →
      ((world.grown (Quotients.parts equality quotient maker lifter inducter)).making maker).Settled → first.Became before promised ((world.grown (Quotients.parts equality quotient maker lifter inducter)).making maker) more waits
  /-- the type of the texts, which has no cases and no levels of its own, and the truths a comparison of texts gives -/
  | literals {world : World} {all : Dependences} {waits : Int → Prop} {yes no : Term} {text : Int} {declared : Declared} : first.Became before promised world all waits → world.text = none → world.truths = none → world.declared text = some declared → declared.levels = [] → declared.type = .sort (.successor .zero) → declared.kind = .postulate → world.block text = none → ¬ waits text → world.Truths yes no →
      first.Became before promised { world with text := some (.constant text []), truths := some (yes, no) } all waits
  /-- the counts, whose type and cases are declared so -/
  | counts {world : World} {all : Dependences} {waits : Int → Prop} {counting : Counting} : first.Became before promised world all waits → world.counting = none → counting.Of world → (world.numbering counting).Settled → first.Became before promised (world.numbering counting) all waits
  /-- the int's two cases -/
  | signs {world : World} {all : Dependences} {waits : Int → Prop} {natural negative : Term} : first.Became before promised world all waits → world.signs = none → world.Signed natural negative → (world.signing natural negative).Settled → first.Became before promised (world.signing natural negative) all waits
  /-- a function computed at once, whose equations are declared, and rest on no promise: only words for types wait then -/
  | binds {world : World} {all : Dependences} {waits : Int → Prop} {id : Int} {kind : Shortcut} : first.Became before promised world all waits → (∀ other, waits other → world.Word other) → id ≠ 0 → world.Binds id kind → first.Became before promised (world.binding id kind) all waits
theorem World.Became.then {one two three : World} {a b c : Dependences} {before between after : Int → Prop} (first : one.Became a before two b between) (next : two.Became b between three c after) : one.Became a before three c after := by
  induction next with
  | same => exact first
  | declares _ free kept by_ licensed apart settled ih => exact .declares ih free kept by_ licensed apart settled
  | promises _ free kept kind licensed apart settled ih => exact .promises ih free kept kind licensed apart settled
  | block _ vacant blocked settled ih => exact .block ih vacant blocked settled
  | quotients _ none_ equates opens fresh joined settled ih => exact .quotients ih none_ equates opens fresh joined settled
  | literals _ none_ bare known one type kind plain waits truths ih => exact .literals ih none_ bare known one type kind plain waits truths
  | counts _ none_ are settled ih => exact .counts ih none_ are settled
  | signs _ none_ are settled ih => exact .signs ih none_ are settled
  | binds _ calm apart binds ih => exact .binds ih calm apart binds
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
/-- The world where nothing is declared. -/
def World.empty : World := ⟨fun _ => none, fun _ => none, fun _ _ => False, none, none, none, none, none, 0⟩
/-- A world that came of nothing by steps the rules license, where these promises are not kept yet. -/
abbrev World.Came (world : World) (all : Dependences) (waits : Int → Prop) : Prop := World.empty.Became (fun _ => none) (fun _ => False) world all waits

/-- What a declaration names does not come back to it, where the dependences with it have no circle. -/
theorem Dependences.apart_of {all : Dependences} {id : Int} {one : Dependence} (founded : WellFounded fun used id' => (all.with id one).Names id' used) {used : Int} (names : one.names used) : ¬ all.Reaches used id := by
  have here : (all.with id one).Names id used := ⟨one, by simp [Dependences.with], names⟩
  have there {a b : Int} (reaches : all.Reaches a b) : b = id → (all.with id one).Reaches a b := by
    induction reaches with
    | here => exact fun _ => .here
    | @through a next last step _ ih =>
      intro same
      by_cases at_ : a = id
      · subst at_ same; exact .here
      · obtain ⟨told, is, among⟩ := step
        exact .through ⟨told, by simp [Dependences.with, at_, is], among⟩ (ih same)
  intro reaches
  have circle : ∀ x, x = id → (all.with id one).Reaches x id → False := by
    have no : ∀ x, ∀ y, (all.with id one).Names x y → (all.with id one).Reaches y x → False := fun x => by
      induction founded.apply x with
      | intro x _ ih =>
        intro y names reaches
        cases reaches with
        | here => exact ih x names x names .here
        | through step rest => exact ih y names _ step (rest.then (.through names .here))
    exact fun _ _ _ => no id used here (there reaches rfl)
  exact circle id rfl .here
rests_on Dependences.apart_of
/-- A declaration let in is such a step. -/
theorem LetIn.became {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {id : Int} {d : Value} {declared : Declared} {law : Bool} {offered : Option Term} {objects : List Object} {state after : State} (h : LetIn world (r.rooted world waits all) id d declared law offered state after) (offers : Offers objects declared law offered d) :
    world.Became all waits (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id⟩) (fun other => waits other ∧ other ≠ id) := by
  obtain ⟨_, rooted, -⟩ := h.rooted.enrolled.exactly
  obtain ⟨free, licensed, settled, goes⟩ := h
  obtain ⟨_, ⟨_, _, _, _, room, _⟩, -⟩ := goes.enrolled.exactly
  obtain ⟨_, _, _, _, _, _, _, _, _, is⟩ := offers
  exact .declares .same free (fun known => (room known).1) is.by licensed (fun _ names => Dependences.apart_of rooted.exact_.founded names) settled
rests_on LetIn.became
/-- So is a promise. -/
theorem PromisedIn.became {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {id : Int} {d : Value} {declared : Declared} {law : Bool} {offered : Option Term} {state after : State} (axiomatic : Axiomatic (r.seen state.objects) d) (bare : offered = none)
    (h : PromisedIn world (r.promising world waits all) id d declared law offered state after) (offers : Offers (r.seen state.objects) declared law offered d) : world.Became all waits (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id) := by
  obtain ⟨_, rooted, -⟩ := (h.rooted axiomatic bare).enrolled.exactly
  obtain ⟨free, licensed, settled, goes⟩ := h
  obtain ⟨_, ⟨_, _, _, _, room, _⟩, -⟩ := goes.enrolled.exactly
  obtain ⟨_, _, _, _, kind, rfl, there, _, _, is⟩ := offers
  obtain ⟨_, _, ⟨⟩, there', kind_is⟩ := axiomatic
  cases there.symm.trans there'
  cases (show some kind = some _ from kind_is)
  subst bare
  have kind_ : declared.kind = .postulate ∧ law = false := by
    generalize word : Value.case (case% "Axiom") [] = said at is
    generalize declared.kind = what at is
    cases is <;> first | exact ⟨rfl, rfl⟩ | simp at word
  obtain ⟨kind_, rfl⟩ := kind_
  exact .promises .same free (fun known => (room known).1) kind_ licensed (fun used names => Dependences.apart_of rooted.exact_.founded (one := ⟨Uses [declared.type], True⟩) ⟨_, List.mem_singleton_self _, names⟩) settled
rests_on PromisedIn.became

/-- `∀ A: Prop, A`. -/
def falsehood : Term := .pi (.sort .zero) (.bound 0)
/-- Nothing in it is only supposed: whatever computes by nothing is a type with its cases, or one of the quotients or the type of the texts. -/
def World.Supposes_nothing (world : World) : Prop := ∀ id declared, world.declared id = some declared → declared.kind = .postulate →
  world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ maker, world.made = some maker ∧ (id = maker ∨ declared.type = Quotients.former))
end Language.Kernel
