/- Forms by the types of what they give. A function that is typed so, and calls only functions that are or whose promise is proven, keeps
   what is good of a state and gives a value of its type. A list is filled by the one function that makes it, and then stays as it is. -/
import framed
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What a value is. An atom's meaning is given with what is good of a state. -/
inductive Ty where
  | int | natural | truth | text | any | never
  | atom (name : String)
  | optional (of : Ty)
  | list (of : Ty)
  | record (word : String) (fields : List (String × Ty))
  | function (given : List Ty) (gives : Ty)
/-- What a variable holds: a value, or a list its function still fills. -/
inductive Kind where
  | plain (of : Ty)
  | filling (of : Ty)
/-- What a function takes and gives; one that is a value holds variables too. -/
structure Signature where
  held : List (String × Ty)
  given : List Ty
  gives : Kind
/-- What the forms' words mean by their types. -/
structure Lexicon where
  signed : String → Signature → Prop
  kept : List (String × Ty)
  part : String → String → Ty → Prop
  builds : String → List Ty → String → Prop
  splits : String → String → List Ty → Prop
  /-- the words of all cases of an atom -/
  words : String → List String → Prop

/-- Values one by one of these types. -/
inductive Each {α β : Type} (is : α → β → Prop) : List α → List β → Prop
  | nil : Each is [] []
  | cons {a as b bs} : is a b → Each is as bs → Each is (a :: as) (b :: bs)
theorem Each.length {α β : Type} {is : α → β → Prop} {as : List α} {bs : List β} (h : Each is as bs) : as.length = bs.length := by induction h <;> simp_all
theorem Each.imp {α β : Type} {is is' : α → β → Prop} {as : List α} {bs : List β} (h : Each is as bs) (all : ∀ a b, is a b → is' a b) : Each is' as bs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (all _ _ one) ih

variable {L : Lexicon}
/-- A value of a type, by the objects that do not change. -/
inductive Is (L : Lexicon) (atom : String → Value → Prop) (objects : List Object) : Ty → Value → Prop
  | int (n : Int) : Is L atom objects .int (.int n)
  | natural (n : Nat) : Is L atom objects .natural (.int n)
  | truth (t : Bool) : Is L atom objects .truth (.truth t)
  | text (t : String) : Is L atom objects .text (.text t)
  | any (value : Value) : Is L atom objects .any value
  | atom {name : String} {value : Value} : atom name value → Is L atom objects (.atom name) value
  | missing {of : Ty} : Is L atom objects (.optional of) .nothing
  | present {of : Ty} {value : Value} : Is L atom objects of value → Is L atom objects (.optional of) value
  | list {of : Ty} {address : Nat} {items : List Value} : objects[address]? = some (.list items) → (∀ item ∈ items, Is L atom objects of item) → Is L atom objects (.list of) (.object address)
  | record {word : String} {fields : List (String × Ty)} {address : Nat} {held : List (String × Value)} (read : String → Value) : objects[address]? = some (.record word held) → held.map (·.1) = fields.map (·.1) →
      (∀ field of, (field, of) ∈ fields → held.lookup field = some (read field)) → (∀ field of, (field, of) ∈ fields → Is L atom objects of (read field)) → Is L atom objects (.record word fields) (.object address)
  | function {key : String} {names : List (String × Ty)} {given : List Ty} {gives : Ty} {held : List (String × Value)} (types : String → Ty) : L.signed key ⟨names, given, .plain gives⟩ →
      (∀ name value, held.lookup name = some value → (name, types name) ∈ names) → (∀ name value, held.lookup name = some value → Is L atom objects (types name) value) → Is L atom objects (.function given gives) (.function key held)
theorem Is.later {atom atom' : String → Value → Prop} {objects others : List Object} {of : Ty} {value : Value} (h : Is L atom objects of value) (sees : Sees objects others) (more : ∀ name value, atom name value → atom' name value) : Is L atom' others of value := by
  induction h with
  | int | natural | truth | text | any | missing => constructor
  | atom is => exact .atom (more _ _ is)
  | present _ ih => exact .present ih
  | list there _ ih => exact .list (sees there (by nofun)) ih
  | record read there names reads _ ih => exact .record read (sees there (by nofun)) names reads ih
  | function types signed among _ ih => exact .function types signed among ih

/-- What is good of a state, by a world that grows; the objects beside it are this now, and nothing good is said of them. -/
structure Ground (L : Lexicon) (World : Type) where
  grows : World → World → Prop
  own : World → Nat → Bool
  atom : World → String → List Object → Value → Prop
  good : World → List (Nat × Object) → List (String × Value) → List Object → Prop
  still : ∀ world, grows world world
  grown : ∀ {one two three}, grows one two → grows two three → grows one three
  later : ∀ {world world' name objects others value}, grows world world' → Sees objects others → atom world name objects value → atom world' name others value
  low : ∀ {world beside globals objects address}, good world beside globals objects → (own world address || beside.any (·.1 == address)) = true → address < objects.length
  there : ∀ {world beside globals objects one}, good world beside globals objects → one ∈ beside → objects[one.1]? = some one.2
  more : ∀ {world beside globals objects} more, good world beside globals objects → good world beside globals (objects ++ more)
  apart : ∀ {world before one beside globals objects}, good world (before ++ one :: beside) globals objects → own world one.1 = false ∧ (before ++ beside).any (·.1 == one.1) = false
  opens : ∀ {world before beside globals objects} items, good world (before ++ beside) globals objects → good world (before ++ (objects.length, .list items) :: beside) globals (objects ++ [.list items])
  changes : ∀ {world before beside globals objects address items} items', good world (before ++ (address, .list items) :: beside) globals objects → good world (before ++ (address, .list items') :: beside) globals (objects.set address (.list items'))
  fewer : ∀ {world before between beside globals objects}, good world (before ++ (between ++ beside)) globals objects → good world (before ++ beside) globals objects
  turns : ∀ {world one before beside globals objects}, good world (one :: (before ++ beside)) globals objects → good world (before ++ one :: beside) globals objects
  shares : ∀ {world beside globals objects key of value}, (key, of) ∈ L.kept → good world beside globals objects → good world beside (replaced key value globals) objects
  part : ∀ {world beside globals objects name field of value part}, good world beside globals objects → L.part name field of → atom world name (hide (fun address => own world address || beside.any (·.1 == address)) objects) value →
    (∀ locals world', (State.mk locals globals objects world').part field value = some part) → Is L (atom world · (hide (fun address => own world address || beside.any (·.1 == address)) objects)) (hide (fun address => own world address || beside.any (·.1 == address)) objects) of part
  builds : ∀ {world word types name objects parts}, L.builds word types name → Each (Is L (atom world · objects) objects) types parts → atom world name objects (.case word parts)
  splits : ∀ {world word types name objects parts}, L.splits name word types → atom world name objects (.case word parts) → Each (Is L (atom world · objects) objects) types parts
  words : ∀ {world name words objects value}, L.words name words → atom world name objects value → ∃ word ∈ words, ∃ parts, value = .case word parts

variable {World : Type} {G : Ground L World} {world world' : World} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects others : List Object}
/-- The objects but those of the state's own and those beside. -/
def Ground.shown (G : Ground L World) (world : World) (beside : List (Nat × Object)) (objects : List Object) : List Object := hide (fun address => G.own world address || beside.any (·.1 == address)) objects
abbrev Ground.is (G : Ground L World) (world : World) (objects : List Object) : Ty → Value → Prop := Is L (G.atom world · objects) objects
theorem Ground.is_later {of : Ty} {value : Value} (h : G.is world objects of value) (grows : G.grows world world') (sees : Sees objects others) : G.is world' others of value :=
  h.later sees fun _ _ => G.later grows sees
theorem hidden_sees {one two : Nat → Bool} (all : ∀ address, two address = true → objects[address]? ≠ none → one address = true) (sees : Sees objects others) : Sees (hide one objects) (hide two others) := by
  intro address object there shown
  simp only [hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there ⊢
  obtain ⟨object', at_, is⟩ := there
  by_cases h : one address = true
  · rw [ite_eq_left h] at is; exact absurd is.symm shown
  · rw [ite_eq_right h] at is; subst is
    refine ⟨object', sees at_ shown, ite_eq_right fun g => h (all _ g (by rw [at_]; nofun))⟩
/-- A state that is good, whose constants made so far are of their types. -/
structure Fine (G : Ground L World) (world : World) (beside : List (Nat × Object)) (globals : List (String × Value)) (objects : List Object) : Prop where
  good : G.good world beside globals objects
  kept : ∀ key of, (key, of) ∈ L.kept → ∀ value, globals.lookup key = some value → G.is world (G.shown world beside objects) of value
theorem Ground.shown_more (more : List Object) : Sees (G.shown world beside objects) (G.shown world beside (objects ++ more)) := hidden_sees (fun _ is _ => is) (Sees.more _)
theorem Ground.shown_new {before : List (Nat × Object)} (items : List Value) : Sees (G.shown world (before ++ beside) objects) (G.shown world (before ++ (objects.length, .list items) :: beside) (objects ++ [.list items])) :=
  hidden_sees (fun address is there => by
    simp only [List.any_append, List.any_cons, Bool.or_eq_true, beq_iff_eq] at is ⊢
    rcases is with is | is | is | is
    · exact .inl is
    · exact .inr (.inl is)
    · subst is; simp at there
    · exact .inr (.inr is)) (Sees.more _)
theorem Ground.shown_fewer {less more : List (Nat × Object)} (within : ∀ one ∈ less, one ∈ more) : Sees (G.shown world more objects) (G.shown world less objects) :=
  hidden_sees (fun address is _ => by
    simp only [Bool.or_eq_true, List.any_eq_true] at is ⊢
    exact is.imp id fun ⟨one, among, same⟩ => ⟨one, within one among, same⟩) fun there _ => there
theorem Ground.shown_there {address : Nat} {object : Object} (there : objects[address]? = some object) (own : G.own world address = false) (apart : beside.any (·.1 == address) = false) : (G.shown world beside objects)[address]? = some object := by
  simp [Ground.shown, hide, there, own, apart]
theorem Ground.shown_set {address : Nat} {object : Object} (among : (beside.any (·.1 == address)) = true) : G.shown world beside (objects.set address object) = G.shown world beside objects :=
  congrArg State.objects (State.hiding_set (state := State.mk [] [] objects {}) (places := fun address => G.own world address || beside.any (·.1 == address)) (by simp [among]))
theorem Ground.shown_same {others : List (Nat × Object)} (same : others.map (·.1) = beside.map (·.1)) : G.shown world others objects = G.shown world beside objects := by
  have : (fun address => G.own world address || others.any (·.1 == address)) = fun address => G.own world address || beside.any (·.1 == address) := by
    funext address
    have := congrArg (List.any · (· == address)) same
    simpa [List.any_map, Function.comp_def] using congrArg (G.own world address || ·) this
  simp only [Ground.shown, this]
theorem Fine.later {beside' : List (Nat × Object)} (h : Fine G world beside globals objects) (good : G.good world' beside' globals others) (grows : G.grows world world') (sees : Sees (G.shown world beside objects) (G.shown world' beside' others)) : Fine G world' beside' globals others :=
  ⟨good, fun key of among value is => Ground.is_later (h.kept key of among value is) grows sees⟩

/-- A list being filled: where it stands, of what, and what is in it. -/
abbrev Filled := Nat × Ty × List Value
def opened (lists : List Filled) : List (Nat × Object) := lists.map fun one => (one.1, .list one.2.2)
theorem opened_append (one two : List Filled) : opened (one ++ two) = opened one ++ opened two := List.map_append
/-- What a variable holds. -/
def Has (G : Ground L World) (world : World) (objects : List Object) (lists : List Filled) : Kind → Value → Prop
  | .plain of, value => G.is world objects of value
  | .filling of, value => ∃ address items, value = .object address ∧ (address, of, items) ∈ lists
/-- A function of these variables is at work: the state is good, and the lists it fills and its variables are of their types. -/
structure Inside (G : Ground L World) (variables : List (String × Kind)) (world : World) (beside : List (Nat × Object)) (lists : List Filled) (state : State) : Prop where
  fine : Fine G world (opened lists ++ beside) state.globals state.objects
  filled : ∀ one ∈ lists, ∀ item ∈ one.2.2, G.is world (G.shown world (opened lists ++ beside) state.objects) one.2.1 item
  locals : ∀ name kind, (name, kind) ∈ variables → ∀ value, state.locals.lookup name = some value → Has G world (G.shown world (opened lists ++ beside) state.objects) lists kind value
/-- What was good is so still. -/
structure Later (G : Ground L World) (world : World) (beside : List (Nat × Object)) (lists : List Filled) (objects : List Object) (world' : World) (beside' : List (Nat × Object)) (lists' : List Filled) (objects' : List Object) : Prop where
  grows : G.grows world world'
  sees : Sees (G.shown world (opened lists ++ beside) objects) (G.shown world' (opened lists' ++ beside') objects')
  lists : ∀ address of items, (address, of, items) ∈ lists → ∃ items', (address, of, items') ∈ lists'
theorem Later.same {lists : List Filled} : Later G world beside lists objects world beside lists objects := ⟨G.still _, fun there _ => there, fun _ _ items is => ⟨items, is⟩⟩
theorem Later.then {w1 w2 w3 : World} {b1 b2 b3 : List (Nat × Object)} {l1 l2 l3 : List Filled} {o1 o2 o3 : List Object} (one : Later G w1 b1 l1 o1 w2 b2 l2 o2) (two : Later G w2 b2 l2 o2 w3 b3 l3 o3) : Later G w1 b1 l1 o1 w3 b3 l3 o3 :=
  ⟨G.grown one.grows two.grows, Sees.then one.sees two.sees, fun address of items is => let ⟨items', is⟩ := one.lists address of items is; two.lists _ _ _ is⟩
theorem Has.later {beside' : List (Nat × Object)} {lists lists' : List Filled} {kind : Kind} {value : Value} (h : Has G world (G.shown world (opened lists ++ beside) objects) lists kind value) (more : Later G world beside lists objects world' beside' lists' others) :
    Has G world' (G.shown world' (opened lists' ++ beside') others) lists' kind value := by
  cases kind with
  | plain => exact Ground.is_later h more.grows more.sees
  | filling => obtain ⟨address, items, rfl, is⟩ := h; obtain ⟨items', is⟩ := more.lists _ _ _ is; exact ⟨address, items', rfl, is⟩

/-- What a form that ends with a value of this kind has done: a list to be filled stands beside. -/
def Done (G : Ground L World) (variables : List (String × Kind)) (world : World) (beside : List (Nat × Object)) (lists : List Filled) (before after : State) : Kind → Value → Prop
  | .plain of, value => ∃ world' lists', Later G world beside lists before.objects world' beside lists' after.objects ∧ Inside G variables world' beside lists' after ∧ G.is world' (G.shown world' (opened lists' ++ beside) after.objects) of value
  | .filling of, value => ∃ world' lists' address items, value = .object address ∧ Later G world beside lists before.objects world' ((address, .list items) :: beside) lists' after.objects ∧
      Inside G variables world' ((address, .list items) :: beside) lists' after ∧ ∀ item ∈ items, G.is world' (G.shown world' (opened lists' ++ (address, .list items) :: beside) after.objects) of item
/-- How a form ends, where a return gives a value of the kind `gives`. Of one that ends otherwise nothing is said. -/
def Comes (G : Ground L World) (variables : List (String × Kind)) (gives : Kind) (world : World) (beside : List (Nat × Object)) (lists : List Filled) (before : State) (kind : Kind) : State × Outcome → Prop
  | (after, .value value) => Done G variables world beside lists before after kind value
  | (after, .given value) => Done G variables world beside lists before after gives value
  | (after, .left) | (after, .next) => ∃ world' lists', Later G world beside lists before.objects world' beside lists' after.objects ∧ Inside G variables world' beside lists' after
  | _ => True
/-- What a call leaves behind. -/
def Left (G : Ground L World) (world : World) (beside : List (Nat × Object)) (objects : List Object) (after : State) : Kind → Value → Prop
  | .plain of, value => ∃ world', G.grows world world' ∧ Sees (G.shown world beside objects) (G.shown world' beside after.objects) ∧ Fine G world' beside after.globals after.objects ∧ G.is world' (G.shown world' beside after.objects) of value
  | .filling of, value => ∃ world' address items, value = .object address ∧ G.grows world world' ∧ Sees (G.shown world beside objects) (G.shown world' ((address, .list items) :: beside) after.objects) ∧ Fine G world' ((address, .list items) :: beside) after.globals after.objects ∧
      ∀ item ∈ items, G.is world' (G.shown world' ((address, .list items) :: beside) after.objects) of item
/-- A function does what its signature says, as far as its runs of this depth end. -/
def Answers (G : Ground L World) (program : Program) (depth : Nat) (function : Function) (signature : Signature) : Prop :=
  ∀ world beside held values globals objects world', Fine G world beside globals objects →
    (∀ name value, held.lookup name = some value → ∃ of, (name, of) ∈ signature.held ∧ G.is world (G.shown world beside objects) of value) → Each (G.is world (G.shown world beside objects)) signature.given values →
    match run program depth ⟨held ++ function.parameters.zip values, globals, objects, world'⟩ function.body with
    | (after, .value value) | (after, .given value) => Left G world beside objects after signature.gives value
    | _ => True

/-! ### The rules -/

/-- What an operation takes and gives. -/
inductive Prim : String → List Ty → Kind → Prop
  | int {name : String} : name ∈ ["int.add", "int.sub", "int.mul", "int.div", "int.rem", "int.and", "int.or", "int.xor", "int.shl", "int.shr"] → Prim name [.int, .int] (.plain .int)
  | test {name : String} : name ∈ ["int.lt", "int.le", "int.gt", "int.ge", "i64.eq", "i64.ne"] → Prim name [.int, .int] (.plain .truth)
  | missing {of : Ty} : Prim "ref.is_null" [of] (.plain .truth)
  | same_text : Prim "text.equal" [.text, .text] (.plain .truth)
  | join : Prim "text.join" [.text, .text] (.plain .text)
  | same_tag {one two : Ty} : Prim "tag_equal" [one, two] (.plain .truth)
  | itself {one two : Ty} : Prim "same_object" [one, two] (.plain .truth)
  | taken {of : Ty} : Prim "optional_value" [.optional of] (.plain of)
  | box {of : Ty} : Prim "box" [of] (.plain of)
  | raise {of : Ty} : Prim "raise_text" [of] (.plain .never)
  | opposite : Prim "i32.eqz" [.truth] (.plain .truth)
  | bytes : Prim "array.len" [.text] (.plain .int)
  | byte : Prim "array.get_u" [.text, .int] (.plain .int)
  | part : Prim "text.view" [.text, .int, .int] (.plain .text)
  | digits : Prim "int.text" [.int] (.plain .text)
  | count {of : Ty} : Prim "list_count" [.list of] (.plain .int)
  | item {of : Ty} : Prim "list_item" [.list of, .int] (.plain of)
  | slice {of : Ty} : Prim "list_slice" [.list of, .int, .int] (.filling of)
  /-- none of these has a meaning yet -/
  | stuck {name : String} {types : List Ty} : name ∈ ["array.new_default", "array.copy"] → Prim name types (.plain .never)
/-- A value of the one type is one of the other. -/
inductive Sub : Ty → Ty → Prop
  | any {of : Ty} : Sub of .any
  | never {of : Ty} : Sub .never of
  | natural : Sub .natural .int
  | optional {of : Ty} : Sub of (.optional of)
  | within {one two : Ty} : Sub one two → Sub (.optional one) (.optional two)
mutual
/-- What the names of a pattern hold, where a value of this type fits it. -/
inductive Asks (L : Lexicon) : Pattern → Ty → List (String × Ty) → Prop
  | any {of : Ty} : Asks L .any of []
  | name {key : String} {of : Ty} : Asks L (.name key) of [(key, of)]
  | number {n : Int} {of : Ty} : Asks L (.number n) of []
  | truth {t : Bool} {of : Ty} : Asks L (.truth t) of []
  | text {t : String} {of : Ty} : Asks L (.text t) of []
  | case {word name : String} {parts : List Pattern} {types : List Ty} {holds : List (String × Ty)} : L.splits name word types → AllAsk L parts types holds → Asks L (.case word parts) (.atom name) holds
  | optional {word : String} {parts : List Pattern} {of : Ty} {holds : List (String × Ty)} : Asks L (.case word parts) of holds → Asks L (.case word parts) (.optional of) holds
inductive AllAsk (L : Lexicon) : List Pattern → List Ty → List (String × Ty) → Prop
  | nil : AllAsk L [] [] []
  | cons {pattern : Pattern} {patterns : List Pattern} {of : Ty} {types : List Ty} {first more : List (String × Ty)} : Asks L pattern of first → AllAsk L patterns types more → AllAsk L (pattern :: patterns) (of :: types) (first ++ more)
end
/-- A pattern every value fits. -/
def _root_.Language.Forms.Pattern.open : Pattern → Prop
  | .any | .name _ => True
  | _ => False
/-- One of these patterns fits each value of the type, or the result may be missing. -/
inductive Covers (L : Lexicon) (patterns : List Pattern) : Ty → Kind → Prop
  | any {of : Ty} {kind : Kind} {pattern : Pattern} : pattern ∈ patterns → pattern.open → Covers L patterns of kind
  | words {name : String} {words : List String} {kind : Kind} : L.words name words → (∀ word ∈ words, ∃ parts types, .case word parts ∈ patterns ∧ L.splits name word types ∧ parts.length = types.length ∧ ∀ part ∈ parts, part.open) → Covers L patterns (.atom name) kind
  | missing {of other : Ty} : Covers L patterns of (.plain (.optional other))
  | unasked {of : Ty} : Covers L patterns of (.plain .any)
/-- The function adds an item to a list. -/
def Adds (program : Program) (key : String) : Prop := ∃ xs item, xs ≠ item ∧ program.function key = some ⟨key, [xs, item], .prim "list_add" [.name xs, .name item]⟩
mutual
/-- What a form gives, by these variables of its function, which returns a value of the kind `gives`. -/
inductive Types (L : Lexicon) (program : Program) (variables : List (String × Kind)) (gives : Kind) : Form → Kind → Prop
  | number {n : Int} : Types L program variables gives (.number n) (.plain .int)
  | natural {n : Nat} : Types L program variables gives (.number n) (.plain .natural)
  | truth {t : Bool} : Types L program variables gives (.truth t) (.plain .truth)
  | text {t : String} : Types L program variables gives (.text t) (.plain .text)
  | nothing {of : Ty} : Types L program variables gives .nothing (.plain (.optional of))
  | name {key : String} {of : Ty} : (key, .plain of) ∈ variables → Types L program variables gives (.name key) (.plain of)
  | widens {form : Form} {one two : Ty} : Types L program variables gives form (.plain one) → Sub one two → Types L program variables gives form (.plain two)
  /-- a list made is as it is from here on -/
  | closes {form : Form} {of : Ty} : Types L program variables gives form (.filling of) → Types L program variables gives form (.plain (.list of))
  | block {forms : List Form} {types : List Ty} : AllTypes L program variables gives forms types → Types L program variables gives (.block forms) (.plain (types.getLastD .any))
  | set {key : String} {form : Form} {kind : Kind} : (key, kind) ∈ variables → Types L program variables gives form kind → Types L program variables gives (.set key form) (.plain .any)
  | call {key : String} {given : List Ty} {result : Kind} {arguments : List Form} : L.signed key ⟨[], given, result⟩ → AllTypes L program variables gives arguments given → Types L program variables gives (.call key arguments) result
  | adds {key list : String} {of : Ty} {item : Form} : Adds program key → (list, .filling of) ∈ variables → Types L program variables gives item (.plain of) → Types L program variables gives (.call key [.name list, item]) (.plain .any)
  | choose {condition yes no : Form} {kind : Kind} : Types L program variables gives condition (.plain .truth) → Types L program variables gives yes kind → Types L program variables gives no kind → Types L program variables gives (.choose condition yes no) kind
  | loop {condition body : Form} {of : Ty} : Types L program variables gives condition (.plain .truth) → Types L program variables gives body (.plain of) → Types L program variables gives (.loop condition body) (.plain .any)
  | count {key : String} {limit body : Form} {of : Ty} : (key, .plain .int) ∈ variables → (limitOf key, .plain .int) ∈ variables → Types L program variables gives limit (.plain .int) → Types L program variables gives body (.plain of) → Types L program variables gives (.count key limit body) (.plain .any)
  | give {form : Form} {of : Ty} : Types L program variables gives form gives → Types L program variables gives (.give form) (.plain of)
  | leave {of : Ty} : Types L program variables gives .leave (.plain of)
  | again {of : Ty} : Types L program variables gives .again (.plain of)
  | prim {name : String} {given : List Ty} {result : Kind} {arguments : List Form} : Prim name given result → AllTypes L program variables gives arguments given → Types L program variables gives (.prim name arguments) result
  | case {word name : String} {types : List Ty} {parts : List Form} : L.builds word types name → AllTypes L program variables gives parts types → Types L program variables gives (.case word parts) (.plain (.atom name))
  | record {word : String} {fields : List String} {types : List Ty} {parts : List Form} : fields.Nodup → AllTypes L program variables gives parts types → Types L program variables gives (.record word fields parts) (.plain (.record word (fields.zip types)))
  | get {subject : Form} {field word : String} {fields : List (String × Ty)} {of : Ty} : Types L program variables gives subject (.plain (.record word fields)) → (field, of) ∈ fields → Types L program variables gives (.get subject field) (.plain of)
  | part {subject : Form} {field name : String} {of : Ty} : Types L program variables gives subject (.plain (.atom name)) → L.part name field of → Types L program variables gives (.get subject field) (.plain of)
  | fits {subject : Form} {of : Ty} {patterns : List Pattern} {results : List Form} {kind : Kind} : Types L program variables gives subject (.plain of) → Arms L program variables gives of patterns results kind → Covers L patterns of kind → Types L program variables gives (.fits subject patterns results) kind
  | listed {items : List Form} {of : Ty} {types : List Ty} : AllTypes L program variables gives items types → (∀ type ∈ types, type = of) → Types L program variables gives (.listed items) (.filling of)
  | function {key : String} {held : List (String × Ty)} {given : List Ty} {result : Ty} : L.signed key ⟨held, given, .plain result⟩ → (∀ one ∈ held, (one.1, .plain one.2) ∈ variables) → Types L program variables gives (.function key (held.map (·.1))) (.plain (.function given result))
  | apply {function : Form} {arguments : List Form} {given : List Ty} {result : Ty} : Types L program variables gives function (.plain (.function given result)) → AllTypes L program variables gives arguments given → Types L program variables gives (.apply function arguments) (.plain result)
  | kept {key : String} {form : Form} {of : Ty} : (key, of) ∈ L.kept → Types L program variables gives form (.plain of) → Types L program variables gives (.kept key form) (.plain of)
inductive AllTypes (L : Lexicon) (program : Program) (variables : List (String × Kind)) (gives : Kind) : List Form → List Ty → Prop
  | nil : AllTypes L program variables gives [] []
  | cons {form : Form} {forms : List Form} {of : Ty} {types : List Ty} : Types L program variables gives form (.plain of) → AllTypes L program variables gives forms types → AllTypes L program variables gives (form :: forms) (of :: types)
inductive Arms (L : Lexicon) (program : Program) (variables : List (String × Kind)) (gives : Kind) : Ty → List Pattern → List Form → Kind → Prop
  | nil {of : Ty} {kind : Kind} : Arms L program variables gives of [] [] kind
  | cons {of : Ty} {pattern : Pattern} {patterns : List Pattern} {result : Form} {results : List Form} {holds : List (String × Ty)} {kind : Kind} : Asks L pattern of holds → (∀ one ∈ holds, (one.1, .plain one.2) ∈ variables) → Types L program variables gives result kind →
      Arms L program variables gives of patterns results kind → Arms L program variables gives of (pattern :: patterns) (result :: results) kind
end
/-- A function's body, by its variables: it may give the list it has filled. -/
inductive Body (L : Lexicon) (program : Program) (variables : List (String × Kind)) (gives : Kind) : Form → Prop
  | whole {form : Form} : Types L program variables gives form gives → Body L program variables gives form
  | filled {forms : List Form} {types : List Ty} {name : String} {of : Ty} : AllTypes L program variables gives forms types → (name, .filling of) ∈ variables → gives = .plain (.list of) → Body L program variables gives (.block (forms ++ [.name name]))
/-- Every form typed does as its type says, in runs of this depth. -/
def Hold (G : Ground L World) (program : Program) (depth : Nat) : Prop := ∀ {variables : List (String × Kind)} {gives kind : Kind} {form : Form}, Types L program variables gives form kind → (variables.map (·.1)).Nodup →
  ∀ {world : World} {beside : List (Nat × Object)} {lists : List Filled} {state : State}, Inside G variables world beside lists state → Comes G variables gives world beside lists state kind (run program depth state form)
/-- Every function of the lexicon keeps the promise of its signature, in runs of this depth. -/
def Keeps (G : Ground L World) (program : Program) (depth : Nat) : Prop := ∀ {key : String} {signature : Signature}, L.signed key signature →
  ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧ Answers G program depth function signature
/-- A door: what it does is proven of itself, from what all others do in shorter runs. -/
def Opens (G : Ground L World) (program : Program) (function : Function) (signature : Signature) : Prop :=
  ∀ depth, (∀ less, less < depth → Hold G program less ∧ Keeps G program less) → Answers G program depth function signature
/-- Every function of the lexicon is typed, or a door. -/
structure Typed (G : Ground L World) (program : Program) : Prop where
  room : program.room = .endless
  kept : (L.kept.map (·.1)).Nodup
  signed : ∀ key signature, L.signed key signature → ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧
    (Opens G program function signature ∨ ∃ variables, (variables.map (·.1)).Nodup ∧ (∀ one ∈ signature.held ++ function.parameters.zip signature.given, (one.1, .plain one.2) ∈ variables) ∧ Body L program variables signature.gives function.body)
end Language.Forms.Typing
