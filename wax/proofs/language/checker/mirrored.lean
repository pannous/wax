/- What the objects of one run say, the objects of a run alike to it say too: a term is the same term wherever its objects stand. -/
import first_reads
import licensing
import inductive_declared
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {places : List Nat} {objects others : List Object}

/-- Each of these objects stands among the others, at its place. -/
def Mirrors (places : List Nat) (objects others : List Object) : Prop := ∀ (address : Nat) object, objects[address]? = some object → object ≠ .hidden → ∃ place other, places[address]? = some place ∧ others[place]? = some other ∧ ObjectLike places object other
theorem Mirrors.record (h : Mirrors places objects others) {address : Nat} {word : String} {fields : List (String × Value)} {value : Value} (there : objects[address]? = some (.record word fields)) (like : Like places (.object address) value) :
    ∃ place kept, value = .object place ∧ others[place]? = some (.record word kept) ∧ HeldLike places fields kept := by
  obtain ⟨place, other, at_, here, same⟩ := h address _ there (by nofun)
  cases like with | object is => rw [is] at at_; cases at_; cases same with | record _ fields => exact ⟨_, _, rfl, here, fields⟩
theorem Mirrors.list (h : Mirrors places objects others) {address : Nat} {items : List Value} {value : Value} (there : objects[address]? = some (.list items)) (like : Like places (.object address) value) :
    ∃ place kept, value = .object place ∧ others[place]? = some (.list kept) ∧ AllLike places items kept := by
  obtain ⟨place, other, at_, here, same⟩ := h address _ there (by nofun)
  cases like with | object is => rw [is] at at_; cases at_; cases same with | list items => exact ⟨_, _, rfl, here, items⟩
theorem Level.held_like (level : Level) {value : Value} (like : Like places level.held value) : value = level.held := by
  induction level generalizing value with
  | zero => cases like with | case _ parts => cases parts; rfl
  | successor _ ih => cases like with | case _ parts => cases parts with | cons one rest => cases rest; rw [ih one]; rfl
  | max _ _ ih jh | imax _ _ ih jh => cases like with | case _ parts => cases parts with | cons one rest => cases rest with | cons two rest => cases rest; rw [ih one, jh two]; rfl
  | parameter _ => cases like with | case _ parts => cases parts with | cons one rest => cases rest; cases one; rfl
theorem levels_like {levels : List Level} {values : List Value} (like : AllLike places (levels.map Level.held) values) : values = levels.map Level.held := by
  induction levels generalizing values with
  | nil => cases like; rfl
  | cons level _ ih => cases like with | cons one rest => rw [Level.held_like level one, ih rest]; rfl
theorem Mirrors.levels (h : Mirrors places objects others) {address : Nat} {levels : List Level} {value : Value} (there : objects[address]? = some (.list (levels.map Level.held))) (like : Like places (.object address) value) :
    ∃ place, value = .object place ∧ others[place]? = some (.list (levels.map Level.held)) := by
  obtain ⟨place, kept, rfl, here, all⟩ := h.list there like; rw [levels_like all] at here; exact ⟨place, rfl, here⟩
theorem Mirrors.plain (h : Mirrors places objects others) {items : List Value} {value other : Value} (plain : items.all Value.plain) (items_ : Items objects items value) (like : Like places value other) : Items others items other := by
  obtain ⟨address, rfl, there⟩ := items_
  obtain ⟨place, kept, rfl, here, all⟩ := h.list there like; rw [all.plain plain] at here; exact ⟨place, rfl, here⟩
theorem Mirrors.shaped (h : Mirrors places objects others) {address : Nat} {term : Term} {shape : Value} {hash : Int} {value : Value} (there : objects[address]? = some (term.object shape hash)) (like : Like places (.object address) value) :
    ∃ place kept, value = .object place ∧ others[place]? = some (term.object kept hash) ∧ Like places shape kept := by
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest => cases rest with | cons d rest => cases rest with | cons e rest =>
    cases rest; cases b; cases c; cases d; cases e; exact ⟨place, _, rfl, here, a⟩
theorem Named.like (h : Mirrors places objects others) {id : Int} {value other : Value} (named : Named objects id value) (like : Like places value other) : Named others id other := by
  obtain ⟨address, name, list, hash, levels, rfl, there, listed⟩ := named
  obtain ⟨place, kept, rfl, here, shaped⟩ := h.shaped (term := .constant id levels) (shape := .case (case% "Constant") [.text name, .object list, .int id]) there like
  cases shaped with | case _ parts => cases parts with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
    cases rest; cases a; cases c; obtain ⟨p, rfl, at_⟩ := h.levels listed b; exact ⟨_, _, _, _, _, rfl, here, at_⟩
/-- The same term, in both. -/
theorem Held.like (h : Mirrors places objects others) {term : Term} {value other : Value} (held : Held objects term value) (like : Like places value other) : Held others term other := by
  induction term generalizing value other with
  | _ =>
    unfold Held at held ⊢
    obtain ⟨address, shape, hash, rfl, there, is⟩ := held
    obtain ⟨place, kept, rfl, here, shaped⟩ := h.shaped there like
    refine ⟨place, kept, hash, rfl, here, ?_⟩
    dsimp only at is ⊢
    first
      | (subst is; cases shaped with | case _ parts => cases parts with | cons one rest => cases rest; cases one; rfl)
      | (subst is; cases shaped with | case _ parts => cases parts with | cons one rest => cases rest; rw [Level.held_like _ one])
      | (obtain ⟨name, list, rfl, levels⟩ := is
         cases shaped with | case _ parts => cases parts with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
           cases rest; cases a; cases c; obtain ⟨p, rfl, at_⟩ := h.levels levels b; exact ⟨_, _, rfl, at_⟩)
      | (rename_i ih jh; obtain ⟨x, y, rfl, a, b⟩ := is
         cases shaped with | case _ parts => cases parts with | cons one rest => cases rest with | cons two rest => cases rest; exact ⟨_, _, rfl, ih a one, jh b two⟩)
      | (rename_i ih jh; obtain ⟨binder, x, y, rfl, a, b⟩ := is
         cases shaped with | case _ parts => cases parts with | cons zero rest => cases rest with | cons one rest => cases rest with | cons two rest => cases rest; cases zero; exact ⟨_, _, _, rfl, ih a one, jh b two⟩)
      | (rename_i ih jh kh; obtain ⟨binder, x, y, z, rfl, a, b, c⟩ := is
         cases shaped with | case _ parts => cases parts with | cons zero rest => cases rest with | cons one rest => cases rest with | cons two rest => cases rest with | cons three rest => cases rest; cases zero; exact ⟨_, _, _, _, rfl, ih a one, jh b two, kh c three⟩)
      | (obtain ⟨number, list, rfl, a, b⟩ := is
         cases shaped with | case _ parts => cases parts with | cons one rest =>
           cases rest
           obtain ⟨p, kept, rfl, at_, fields⟩ := h.record a one
           cases fields with | cons x rest =>
             cases rest
             obtain ⟨q, kept, rfl, at', all⟩ := h.list b x
             rw [all.plain (by simp [Value.plain])] at at'
             exact ⟨_, _, rfl, at_, at'⟩)
      | (rename_i ih; obtain ⟨x, y, rfl, a, b⟩ := is
         cases shaped with | case _ parts => cases parts with | cons one rest => cases rest with | cons two rest => cases rest with | cons three rest =>
           cases rest; cases two; exact ⟨_, _, rfl, a.like h one, ih b three⟩)
rests_on Held.like

/-! ### What a program gives the kernel -/

theorem Each.like {α : Type} {holds holds' : α → Value → Prop} (h : Mirrors places objects others) (one_ : ∀ one value other, holds one value → Like places value other → holds' one other) {all : List α} {value other : Value} (each : Each objects holds all value) (like : Like places value other) :
    Each others holds' all other := by
  obtain ⟨address, items, rfl, there, long, each⟩ := each
  obtain ⟨place, kept, rfl, here, same⟩ := h.list there like
  refine ⟨place, kept, rfl, here, same.length.trans long, fun n one at_ => ?_⟩
  obtain ⟨item, is, holds⟩ := each n one at_
  obtain ⟨none, _⟩ | ⟨x, y, a, b, like⟩ := same.at n
  · rw [none] at is; cases is
  · rw [is] at a; cases a; exact ⟨y, b, one_ _ _ _ holds like⟩
theorem Offered.like {kind other : Value} {is : Kind} {law : Bool} {offered : Option Term} (h : Mirrors places objects others) (offers : Offered objects kind is law offered) (like : Like places kind other) : Offered others other is law offered := by
  cases offers with
  | postulate => cases like with | case _ parts => cases parts; exact .postulate
  | definition held => cases like with | case _ parts => cases parts with | cons one rest => cases rest; exact .definition (held.like h one)
  | law held => cases like with | case _ parts => cases parts with | cons one rest => cases rest; exact .law (held.like h one)
  | «opaque» held => cases like with | case _ parts => cases parts with | cons one rest => cases rest; exact .opaque (held.like h one)
  | joined => cases like with | case _ parts => cases parts with | cons one rest => cases rest; cases one; exact .joined
  | compared => cases like with | case _ parts => cases parts with | cons one rest => cases rest; cases one; exact .compared
  | row operation a b => cases like with | case _ parts => cases parts with | cons one rest => cases rest; cases one; exact .row operation a b
theorem Offers.like {declared : Declared} {law : Bool} {offered : Option Term} {d other : Value} (h : Mirrors places objects others) (offers : Offers objects declared law offered d) (like : Like places d other) : Offers others declared law offered other := by
  obtain ⟨address, name, levels, type, kind, rfl, there, names, held, offers⟩ := offers
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest => cases rest with | cons d rest =>
    cases rest; cases a; exact ⟨place, _, _, _, _, rfl, here, h.plain (by simp [Value.plain]) names b, held.like h c, offers.like h d⟩
theorem WritesCase.like {case : Term} {value other : Value} (h : Mirrors places objects others) (writes : WritesCase objects case value) (like : Like places value other) : WritesCase others case other := by
  obtain ⟨address, name, type, rfl, there, held⟩ := writes
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest; cases a; exact ⟨place, _, _, rfl, here, held.like h b⟩
theorem WritesType.like {type : WrittenType} {value other : Value} (h : Mirrors places objects others) (writes : WritesType objects type value) (like : Like places value other) : WritesType others type other := by
  obtain ⟨address, name, x, cases_, rfl, there, held, all⟩ := writes
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
    cases rest; cases a; exact ⟨place, _, _, _, rfl, here, held.like h b, all.like (holds' := WritesCase others) h (fun _ _ _ => WritesCase.like h) c⟩
theorem Writes.like {block : WrittenBlock} {value other : Value} (h : Mirrors places objects others) (writes : Writes objects block value) (like : Like places value other) : Writes others block other := by
  obtain ⟨address, levels, list, rfl, there, all⟩ := writes
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
    cases rest; cases b; exact ⟨place, _, _, rfl, here, all.like (holds' := WritesType others) h (fun _ _ _ => WritesType.like h) c⟩
theorem Levelled.like {levels value other : Value} (h : Mirrors places objects others) (levelled : Levelled objects levels value) (like : Like places value other) : ∃ kept, Levelled others kept other ∧ Like places levels kept := by
  obtain ⟨address, fields, rfl, there, at_⟩ := levelled
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  obtain ⟨none, _⟩ | ⟨x, y, a, b, like⟩ := fields.lookup "levels"
  · rw [none] at at_; cases at_
  · rw [at_] at a; cases a; exact ⟨y, ⟨place, _, rfl, here, b⟩, like⟩
rests_on Offers.like
rests_on Writes.like
rests_on Levelled.like
/-! ### The names of a block's cases -/
variable {called : String → Prop}
theorem Lists.like {says says' : Value → Prop} {value other : Value} (h : Mirrors places objects others) (lists : Lists objects says value) (like : Like places value other) (each : ∀ item item', Like places item item' → says item → says' item') : Lists others says' other := by
  obtain ⟨list, all, rfl, there, told⟩ := lists
  obtain ⟨place, kept, rfl, here, items⟩ := h.list there like
  refine ⟨place, kept, rfl, here, fun item among => ?_⟩
  obtain ⟨at_, is⟩ := List.getElem?_of_mem among
  rcases items.at at_ with ⟨-, none_⟩ | ⟨one, two, a, b, same⟩
  · rw [is] at none_; cases none_
  · cases b.symm.trans is; exact each _ _ same (told _ (List.mem_of_getElem? a))
theorem CaseCalled.like {value other : Value} (h : Mirrors places objects others) (called_ : CaseCalled called objects value) (like : Like places value other) : CaseCalled called others other := by
  obtain ⟨address, name, y, rfl, there, told⟩ := called_
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest =>
    cases rest; cases a; exact ⟨place, _, _, rfl, here, told⟩
theorem TypeCalled.like {value other : Value} (h : Mirrors places objects others) (called_ : TypeCalled called objects value) (like : Like places value other) : TypeCalled called others other := by
  obtain ⟨address, label, x, cases_, rfl, there, told⟩ := called_
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
    cases rest; exact ⟨place, _, _, _, rfl, here, told.like h c fun _ _ like is => is.like h like⟩
theorem BlockCalled.like {value other : Value} (h : Mirrors places objects others) (called_ : BlockCalled called objects value) (like : Like places value other) : BlockCalled called others other := by
  obtain ⟨address, l, p, types, rfl, there, told⟩ := called_
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  cases fields with | cons a rest => cases rest with | cons b rest => cases rest with | cons c rest =>
    cases rest; exact ⟨place, _, _, _, rfl, here, told.like h c fun _ _ like is => is.like h like⟩
rests_on BlockCalled.like
end Language.Kernel
