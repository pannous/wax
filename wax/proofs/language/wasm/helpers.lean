/- The functions that do the operations on lists: what their code does with a list in the store is what the forms say the
   operation does. -/
import spans
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Object)

variable {functions : Array funcinst} {heap : Heap functions}

/-! ### Words of two widths -/

theorem below_unsigned (a b : u64) : relopTyped (.inn .I64) (.int (.LT .U)) (.I64 a) (.I64 b) = boolToU32 (decide (a.toNat < b.toNat)) := rfl
theorem below_unsigned32 (a b : u32) : relopTyped (.inn .I32) (.int (.LT .U)) (.I32 a) (.I32 b) = boolToU32 (decide (a.toNat < b.toNat)) := rfl
theorem same_word32 (a b : u32) : relopTyped (.inn .I32) (.int .EQ) (.I32 a) (.I32 b) = boolToU32 (decide (a = b)) := rfl
theorem turned (yes : Bool) : itestopTyped (.inn .I32) .EQZ (.I32 (boolToU32 yes)) = boolToU32 !yes := by cases yes <;> rfl

/-- A place lies among so many exactly where its word does, and is that word. -/
theorem place_word (ready : heap.ready s) (holds : heap.holds s word p) (few : count ≤ 2 ^ 32) : (word.toNat < count ↔ 0 ≤ p ∧ p < count) ∧ (word.toNat < count → p = word.toNat) := by
  have small : ∀ {w : u64}, w.toNat < count → w.toBitVec.toInt = w.toNat ∧ Small w.toBitVec.toInt := fun {w} less => by
    have is : w.toBitVec.toInt = w.toNat := by rw [BitVec.toInt_eq_toNat_of_lt (by have : w.toBitVec.toNat = w.toNat := rfl; omega)]; rfl
    exact ⟨is, by rw [is]; constructor <;> omega⟩
  have one : word.toNat < count → p = word.toNat := fun less => by
    have ⟨is, small⟩ := small less
    exact ((heap.small ready small).mp holds).symm.trans is
  refine ⟨⟨fun less => ?_, fun ⟨low, high⟩ => ?_⟩, one⟩
  · have := one less; omega
  · have is : (UInt64.ofNat p.toNat).toNat = p.toNat := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have ⟨as, small⟩ := small (w := UInt64.ofNat p.toNat) (by omega)
    have same := (heap.one_word ready holds ((heap.small ready small).mpr (show _ = p by omega))).mpr rfl
    rw [same]; omega

theorem taken32 (a b : u32) : binopTyped (.inn .I32) (.int .SUB) (.I32 a) (.I32 b) = [.I32 (a - b)] := rfl
theorem added32 (a b : u32) : binopTyped (.inn .I32) (.int .ADD) (.I32 a) (.I32 b) = [.I32 (a + b)] := rfl
theorem less32 (a b : u32) : binopTyped (.inn .I32) (.int .SUB) (.I32 a) (.I32 b) = [.I32 (a - b)] := rfl
theorem doubled32 (a b : u32) : binopTyped (.inn .I32) (.int .MUL) (.I32 a) (.I32 b) = [.I32 (a * b)] := rfl
theorem kind64 (w : u64) : (numval.I64 w).ntype = .inn .I64 := rfl
theorem narrow_word (c : u32) : numval.ofBits (.inn .I32) c.toUInt64 = .I32 c := by
  show numval.I32 (UInt32.ofNat c.toUInt64.toNat) = _
  congr 1; rw [← UInt32.toNat_inj]; simp

theorem narrow_cut (w : u64) : numval.ofBits (.inn .I32) (w % 4294967296) = .I32 w.toUInt32 := by
  show numval.I32 (UInt32.ofNat (w % 4294967296).toNat) = _
  congr 1; rw [← UInt32.toNat_inj]; simp

open Lean.Parser.Tactic in
/-- Runs straight code of a function's own, its words' widths changed. -/
syntax "looking " "[" (simpStar <|> simpErase <|> simpLemma),* "]" : tactic
macro_rules | `(tactic| looking [$more,*]) => `(tactic| simp [looks, straight, Span.fields, widens, narrows, below_unsigned, below_unsigned32, same_word32, turned, added32, doubled32, kind32, kind64, wide_word, narrow_word, narrow_cut, $more,*])


/-! ### Reading an item -/

/-- A place at or past the count is refused. -/
def place_checked (base : typeidx) (refusal : List instr) : List instr :=
  [.LOCAL_GET 1, .LOCAL_GET 0, .STRUCT_GET none base 0, widen, .RELOP (.inn .I64) (.int (.LT .U)), .TESTOP (.inn .I32) .EQZ, .IF (._RESULT none) refusal []]
/-- The item at the place, counted from the list's start in its array. -/
def item_read (made : Listing) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .LOCAL_GET 0, .STRUCT_GET none made.place 2, .LOCAL_GET 1, narrow, .BINOP (.inn .I32) (.int .ADD), .ARRAY_GET none made.items]
def item_code (made : Listing) (base : typeidx) (refusal : List instr) : List instr :=
  place_checked base refusal ++ item_read made

/-- After the check the place is one of the list's, or the function raised. -/
theorem checked_ends {s : Memory} {m : moduleinst} {locals : Locals} {span : Span} {p : Int} (refuses : heap.Refuses m refusal noSuchItem) (ready : heap.ready s) (holds : heap.holds s word p)
    (list : locals[0]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (at_ : locals[1]? = some (some (int64 word))) (there : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (h : Within d (s, ⟨locals, m⟩) [] (place_checked base refusal ++ rest) after outcome) :
    (0 ≤ p ∧ p < span.count.toNat ∧ p = word.toNat ∧ Within d (s, ⟨locals, m⟩) [] rest after outcome) ∨
    (¬ (0 ≤ p ∧ p < span.count.toNat) ∧ ∃ (s' : Memory) (exception : exnaddr), heap.Quiet s s' ∧ heap.raised s' exception noSuchItem ∧ after = ((s' : store), ⟨locals, m⟩) ∧ outcome = .thrown exception) := by
  have ⟨below, is⟩ := place_word ready holds (Nat.le_of_lt span.count.toNat_lt)
  have runs : looks s locals [] [.LOCAL_GET 1, .LOCAL_GET 0, .STRUCT_GET none base 0, widen, .RELOP (.inn .I64) (.int (.LT .U)), .TESTOP (.inn .I32) .EQZ] =
      some (locals, [number (.I32 (boolToU32 !decide (word.toNat < span.count.toNat)))]) := by looking [list, at_, there]
  have h := looks_ends runs (by simpa [place_checked] using h)
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  by_cases less : word.toNat < span.count.toNat
  · rw [ite_eq_left (by simp [less, boolToU32])] at body
    obtain ⟨rfl, rfl⟩ := ends_done body
    cases leaves
    have among := below.mp less
    exact .inl ⟨among.1, among.2, is less, by simpa using h⟩
  · rw [ite_eq_right (by simp [less, boolToU32])] at body
    obtain ⟨s', exception, quiet, raised, rfl, rfl⟩ := refuses ready body
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_thrown h
    exact .inr ⟨fun among => less (below.mpr among), s', exception, quiet, raised, rfl, rfl⟩

theorem returns {vs : List val} (h : Within d z [] [] between inside) : between = z ∧ inside = .values (pushed []) := ends_done h

/-- The function that reads an item does what the forms say of it. -/
theorem item_operates {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 2 ∧ gives.length = 1) (code : callee.CODE = .wasm ⟨place, [], item_code made base refusal⟩) (home : callee.MODULE = m)
    (refuses : heap.Refuses m refusal noSuchItem) : heap.Operates m x "list_item" [.list item, .int] item := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons list more =>
  cases more with | cons at_ none =>
  cases none
  obtain ⟨v, rfl⟩ := list.single nofun
  rcases at_.whole with ⟨p, word, rfl, rfl, holds⟩ | ⟨p, rfl⟩; rotate_left; · obtain ⟨where_, rfl⟩ := list.object; exact .inl (by rfl)
  obtain ⟨where_, struct_, kind, span, kept, items, rfl, rfl, there, object, at_struct, own_array, at_array, few, plain, count, room, shares, start, are⟩ := objects.list_ list
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR struct_), int64 word]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  have operates : state.operate "list_item" [.object where_, .int p] = (state, if p < 0 then Language.Forms.noItem else (items[p.toNat]?.map Language.Forms.Outcome.value).getD Language.Forms.noItem) := by
    simp [State.operate, Language.Forms.outside, State.items, object]
  have body : Within lower (s, ⟨#[some (.ref (.REF_STRUCT_ADDR struct_)), some (int64 word)], callee.MODULE⟩) [] (place_checked base refusal ++ item_read made) between inside := by simpa [item_code] using body
  rcases checked_ends refuses ready holds (by simp) (by simp) at_struct body with ⟨low, high, is, body⟩ | ⟨out, s', exception, quiet, raised, rfl, rfl⟩
  · obtain ⟨value, found_⟩ : ∃ value, items[p.toNat]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v, at_v, good⟩ := are _ _ found_
    have at_word : (span.start + word.toUInt32).toNat = span.start.toNat + p.toNat := by
      simp only [Span.stop] at room
      rw [UInt32.toNat_add, UInt64.toNat_toUInt32]; omega
    have runs : looks s #[some (.ref (.REF_STRUCT_ADDR struct_)), some (int64 word)] [] (item_read made) =
        some (#[some (.ref (.REF_STRUCT_ADDR struct_)), some (int64 word)], [v]) := by
      have fetched : kept.FIELDS[(span.start + word.toUInt32).toNat]? = some (.val v) := by rw [at_word]; exact at_v
      looking [item_read, at_struct, at_array, -UInt32.toNat_add, fetched]
    have body := looks_ends (rest := []) runs (by simpa using body)
    obtain ⟨rfl, rfl⟩ := ends_done body
    refine .inr ⟨s, .same ready, by rw [operates]; exact objects, .inl ⟨value, [v], by rw [operates]; simp [found_, show ¬ p < 0 by omega], good, ?_⟩⟩
    exact (gone [v] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
  · obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
    refine .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr ⟨rfl, _, exception, ?_, raised, rfl⟩⟩
    rw [operates]
    by_cases low : p < 0
    · simp [low, Language.Forms.noItem]
    · simp [low, Language.Forms.noItem, List.getElem?_eq_none (show items.length ≤ p.toNat by omega)]
rests_on item_operates

/-! ### Items moved to an array of the list's own -/

/-- A new array of the size on the stack, the list's items copied to its beginning. -/
def copy_code (made : Listing) (l : localidx) (offset : List instr) : List instr :=
  [.ARRAY_NEW_DEFAULT made.items, .LOCAL_SET l, .LOCAL_GET l, .CONST (.I32 0), .LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (offset ++ [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .ARRAY_COPY made.items made.items])
theorem copied_ends {made : Listing} {s : Memory} {m : moduleinst} {locals : Locals} {span : Span} {source : arrayinst} (holds : Holds m made.items kind blank)
    (list : locals[0]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (other : l.toNat ≠ 0) (size : l.toNat < locals.size) (there : s.STRUCTS[address]? = some ⟨type, span.fields⟩) (at_source : s.ARRAYS[span.array]? = some source)
    (few : source.FIELDS.size < 2 ^ 32) (plain : ∀ field ∈ source.FIELDS, ∃ v, field = .val v) (room : span.stop ≤ source.FIELDS.size) (enough : span.count.toNat ≤ n.toNat)
    (offsets : ∀ (s' : store) (stack : List val) now, s'.STRUCTS = s.STRUCTS → looks s' (locals.set! l.toNat now) stack offset = some (locals.set! l.toNat now, number (.I32 span.start) :: stack))
    (h : Within d (s, ⟨locals, m⟩) (pushed [number (.I32 n)]) (copy_code made l offset ++ rest) after outcome) :
    ∃ fields : Array fieldval, fields.size = n.toNat ∧ (∀ field ∈ fields, ∃ v, field = .val v) ∧ (∀ k, k < span.count.toNat → fields[k]? = source.FIELDS[span.start.toNat + k]?) ∧
      Within d ({ s.tostore with ARRAYS := s.ARRAYS ++ #[⟨kind, fields⟩] }, ⟨locals.set! l.toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))), m⟩) [] rest after outcome := by
  have h := fresh_ends holds (stack := []) (by simpa [copy_code] using h)
  have in_source := (Array.getElem?_eq_some_iff.mp at_source).1
  have list' : (locals.set! l.toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))))[0]? = some (some (.ref (.REF_STRUCT_ADDR address))) := (set_else other).trans list
  have at_l : (locals.set! l.toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))))[l.toNat]? = some (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))) := set_there size
  have list_is := list'; have l_is := at_l
  simp only [Array.set!_eq_setIfInBounds] at list_is l_is
  have h := looks_ends (code := [.LOCAL_SET l, .LOCAL_GET l, .CONST (.I32 0), .LOCAL_GET 0, .STRUCT_GET none made.place 1])
    (locals' := locals.set! l.toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size)))) (stack' := [.ref (.REF_ARRAY_ADDR span.array), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)])
    (by looking [list_is, l_is, there, size]) h
  have h := looks_ends (offsets { s.tostore with ARRAYS := s.ARRAYS ++ #[⟨kind, (List.replicate n.toNat (.val blank)).toArray⟩] } _ _ rfl) h
  have h := looks_ends (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 0]) (locals' := locals.set! l.toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))))
    (stack' := [number (.I32 span.count), number (.I32 span.start), .ref (.REF_ARRAY_ADDR span.array), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (by looking [list_is, there]) h
  obtain ⟨fields, same, are, h⟩ := copy_ends holds (target := ⟨kind, (List.replicate n.toNat (.val blank)).toArray⟩) (Nat.ne_of_gt in_source) few plain _ rfl (by simp) ((Array.getElem?_append_left in_source).trans at_source)
    (by simp only [List.size_toArray, List.length_replicate]; exact n.toNat_lt) (Nat.zero_le _) (by simpa using enough) (by simpa [Span.stop] using room) h
  have zero : (0 : u32).toNat = 0 := rfl
  refine ⟨fields, by simpa using same, fun field member => ?_, fun k low => by rw [are, ite_eq_left (by omega), zero, Nat.sub_zero], ?_⟩
  · obtain ⟨k, at_k⟩ := Array.getElem?_of_mem member
    rw [are] at at_k
    split at at_k
    · exact plain _ (Array.mem_of_getElem? at_k)
    · have := Array.mem_of_getElem? at_k
      simp only [List.mem_toArray, List.mem_replicate] at this
      exact ⟨_, this.2⟩
  · have last : (s.ARRAYS ++ #[(⟨kind, (List.replicate n.toNat (.val blank)).toArray⟩ : arrayinst)]).set! s.ARRAYS.size ⟨kind, fields⟩ = s.ARRAYS ++ #[⟨kind, fields⟩] := by
      refine Array.ext_getElem? fun k => ?_
      by_cases here : s.ARRAYS.size = k
      · subst here; rw [set_there (by simp)]; simp
      · rw [set_else here]; simp [Array.getElem?_push, Ne.symm here]
    simp only [last] at h
    exact h
rests_on copied_ends

/-- The struct of a list's type, as the module knows it. -/
def Known (heap : Heap functions) (m : moduleinst) (made : Listing) (type : deftype) : Prop :=
  heap.types made.place = some type ∧ m.TYPES[made.place.toNat]? = some type ∧ ∃ fields, expanddt type = some (.STRUCT fields) ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held
theorem Heap.Listed.known {s : Memory} {place : Nat} {item : Ty} {address : structaddr} {type : deftype} {made : Listing} (listed : heap.Listed m) (ready : heap.ready s) (known : heap.lists.lookup item = some made) (there : s.placed[place]? = some (address, .list item)) (at_ : s.STRUCTS[address]? = some ⟨type, fields⟩) : Known heap m made type := by
  obtain ⟨⟨type', fields', at_type, in_module, expands, _, plain⟩, _⟩ := listed _ _ known
  obtain ⟨x, kept, holds, is, typed⟩ := heap.placed ready _ (List.mem_of_getElem? there)
  cases at_.symm.trans is
  have : x = made.place := by
    have holds : (heap.lists.lookup item).map (·.place) = some x := holds
    rw [known] at holds; cases holds; rfl
  subst this
  cases at_type.symm.trans typed
  exact ⟨at_type, in_module, fields', expands, plain⟩
/-- A field of the list in local 0 written. -/
theorem list_put {s : store} {made : Listing} {kept : Array fieldval} (known : Known heap m made type) (there : s.STRUCTS[address]? = some ⟨type, kept⟩)
    (runs : looks s locals [] code = some (locals, [v, .ref (.REF_STRUCT_ADDR address)])) (h : Within d (s, ⟨locals, m⟩) [] (code ++ .STRUCT_SET made.place at_ :: rest) after outcome) :
    Within d ({ s with STRUCTS := s.STRUCTS.set! address ⟨type, kept.set! at_.toNat (.val v)⟩ }, ⟨locals, m⟩) [] rest after outcome :=
  let ⟨_, in_module, _, expands, plain⟩ := known
  field_ends (stack := []) in_module expands plain there (looks_ends runs h)

/-- The function that gives a list an array of its own. -/
def owned_code (made : Listing) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 4), .BINOP (.inn .I32) (.int .ADD)] ++ (copy_code made 1 [.LOCAL_GET 0, .STRUCT_GET none made.place 2] ++
    [.LOCAL_GET 0, .LOCAL_GET 1, .STRUCT_SET made.place 1, .LOCAL_GET 0, .CONST (.I32 0), .STRUCT_SET made.place 2, .LOCAL_GET 0, .CONST (.I32 0), .STRUCT_SET made.place 3])

/-- The function at this place gives a list an array no other list shares, with room for more. -/
def Heap.Owns (heap : Heap functions) (m : moduleinst) (x : funcidx) (item : Ty) : Prop :=
  ∃ f, m.FUNCS[x.toNat]? = some f ∧ ∀ {d} {s : Memory} {own under objects globals world} {place : Nat} {address : structaddr} {items span type rest after outcome}, heap.ready s → Held heap objects globals world s → s.placed[place]? = some (address, .list item) → objects[place]? = some (.list items) →
    s.spans address span → span.count.toNat + 4 < 2 ^ 32 → Within d (s, own) (under ++ pushed [.ref (.REF_STRUCT_ADDR address)] ++ [.REF_FUNC_ADDR f]) (.CALL_REF type :: rest) after outcome →
      ∃ (s' : Memory) (array : arrayaddr) (kept : arrayinst), heap.Later s s' ∧ Held heap objects globals world s' ∧ s'.spans address ⟨span.count, array, 0, 0⟩ ∧ s'.ARRAYS[array]? = some kept ∧ span.count.toNat < kept.FIELDS.size ∧ Within d (s', own) under rest after outcome

theorem owned_owns {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (listed : heap.Listed m) (at_address : m.FUNCS[x.toNat]? = some f) (found : functions[f]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC [one] [])) (code : callee.CODE = .wasm ⟨place', [l], owned_code made⟩) (blank_l : default_val l.t = some empty) (home : callee.MODULE = m) : heap.Owns m x item := by
  subst home
  refine ⟨f, at_address, fun {d s own under objects globals world place address items span type rest after outcome} ready held there object spans few h => ?_⟩
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR address)]) (by rw [heap.functions_kept ready]; exact found) typed code rfl (by simpa [pushed] using h)
  obtain ⟨kind, at_struct⟩ := spans
  obtain ⟨source, at_source, few', plain, room⟩ : ∃ source, s.ARRAYS[span.array]? = some source ∧ source.FIELDS.size < 2 ^ 32 ∧ (∀ field ∈ source.FIELDS, ∃ v, field = .val v) ∧ span.stop ≤ source.FIELDS.size := by
    cases held.shaped _ _ _ object there with | list spans own kept few plain count room =>
    cases Memory.spans.one ⟨_, at_struct⟩ spans
    exact ⟨_, kept, few, plain, room⟩
  have typing := listed.known ready known there at_struct
  obtain ⟨_, akind, blank, holds⟩ := listed _ _ known
  have more : (span.count + 4).toNat = span.count.toNat + 4 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt few
  have body := looks_ends (s := s.tostore) (locals := #[some (.ref (.REF_STRUCT_ADDR address)), some empty]) (locals' := #[some (.ref (.REF_STRUCT_ADDR address)), some empty]) (stack := []) (stack' := [number (.I32 (span.count + 4))])
    (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 4), .BINOP (.inn .I32) (.int .ADD)]) (by looking [at_struct]) (by simpa [owned_code, blank_l] using body)
  obtain ⟨fields, size, plain', are, body⟩ := copied_ends (l := 1) (n := span.count + 4) (locals := #[some (.ref (.REF_STRUCT_ADDR address)), some empty]) (offset := [.LOCAL_GET 0, .STRUCT_GET none made.place 2]) holds (by simp) (by decide) (by simp) at_struct at_source few' plain room (by omega) (fun s' stack now same => by looking [same, at_struct]) (by simpa only [List.append_assoc] using body)
  let s1 : store := { s.tostore with ARRAYS := s.ARRAYS ++ #[⟨akind, fields⟩] }
  have inside_s := (Array.getElem?_eq_some_iff.mp at_struct).1
  let locals1 : Locals := #[some (.ref (.REF_STRUCT_ADDR address)), some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))]
  have body : Within lower (s1, ⟨locals1, callee.MODULE⟩) [] _ between inside := body
  have body := list_put (v := .ref (.REF_ARRAY_ADDR s.ARRAYS.size)) (code := [.LOCAL_GET 0, .LOCAL_GET 1]) (s := s1) typing at_struct (by looking [locals1]) body
  have body := list_put (v := number (.I32 0)) (code := [.LOCAL_GET 0, .CONST (.I32 0)]) typing (set_there inside_s) (by looking [locals1]) body
  have body := list_put (v := number (.I32 0)) (code := [.LOCAL_GET 0, .CONST (.I32 0)]) typing (set_there (by simpa [Array.set!_eq_setIfInBounds] using inside_s)) (by looking [locals1]) body
  obtain ⟨rfl, rfl⟩ := ends_done body
  obtain ⟨later, held⟩ := held.moved (kind := akind) ready there object at_struct at_source (by have := (span.count + 4).toNat_lt; omega) (by omega) plain' are
  refine ⟨_, s.ARRAYS.size, ⟨akind, fields⟩, later, held, ⟨kind, set_there inside_s⟩, by simp, by simp only; omega, ?_⟩
  have h := (gone [] rfl (.inl rfl)).higher (Nat.le_of_lt ‹_›)
  simpa [Span.fields, Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, s1, pushed, vals_to_instrs] using h
rests_on owned_owns

/-! ### Writing in a list -/

/-- What the store holds of a list object. -/
theorem Held.source {objects : List Object} {s : Memory} {place : Nat} {address : structaddr} {item : Ty} {items : List Value} {span : Span} (held : Held heap objects globals world s) (there : s.placed[place]? = some (address, .list item))
    (object : objects[place]? = some (.list items)) (spans : s.spans address span) :
    ∃ source, s.ARRAYS[span.array]? = some source ∧ source.FIELDS.size < 2 ^ 32 ∧ (∀ field ∈ source.FIELDS, ∃ v, field = .val v) ∧ span.stop ≤ source.FIELDS.size ∧ span.count.toNat = items.length ∧ (span.start = 0 ∨ span.shares.toNat = source.FIELDS.size) := by
  cases held.shaped _ _ _ object there with | list spans' own kept few plain count room shares start =>
  cases spans.one spans'
  exact ⟨_, kept, few, plain, room, count, start⟩
theorem set_same {a : Array α} (there : a[i]? = some x) : a.set! i x = a := by
  refine Array.ext_getElem? fun k => ?_
  by_cases here : i = k
  · subst here; rw [set_there (Array.getElem?_eq_some_iff.mp there).1, there]
  · rw [set_else here]

/-- Where another list may read the place written, the list first gets an array of its own. -/
def owning_code (made : Listing) (owned : funcidx) (place : List instr) : List instr :=
  place ++ [.LOCAL_GET 0, .STRUCT_GET none made.place 3, .RELOP (.inn .I32) (.int (.LT .U)), .IF (._RESULT none) [.LOCAL_GET 0, .CALL owned] []]
theorem owning_ends {made : Listing} {objects : List Object} {s : Memory} {m : moduleinst} {locals : Locals} {place : Nat} {address : structaddr} {item : Ty} {items : List Value} {span : Span} {k : u32}
    (owns : heap.Owns m owned item) (ready : heap.ready s) (held : Held heap objects globals world s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items)) (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (list : locals[0]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (small : span.count.toNat + 4 < 2 ^ 32) (runs : looks s locals [] at_place = some (locals, [number (.I32 k)]))
    (h : Within d (s, ⟨locals, m⟩) [] (owning_code made owned at_place ++ rest) after outcome) :
    ∃ (s' : Memory) (span' : Span), heap.Later s s' ∧ Held heap objects globals world s' ∧ s'.spans address span' ∧ span'.count = span.count ∧ ((s' = s ∧ span' = span ∧ span.shares.toNat ≤ k.toNat) ∨ (span'.start = 0 ∧ span'.shares = 0)) ∧
      Within d (s', ⟨locals, m⟩) [] rest after outcome := by
  have h := looks_ends runs (by simpa [owning_code] using h)
  have h := looks_ends (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 3, .RELOP (.inn .I32) (.int (.LT .U))]) (locals' := locals) (stack' := [number (.I32 (boolToU32 (decide (k.toNat < span.shares.toNat))))]) (by looking [list, at_]) h
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  by_cases less : k.toNat < span.shares.toNat
  · rw [ite_eq_right (by simp [less, boolToU32])] at body
    obtain ⟨f, at_f, does⟩ := owns
    obtain ⟨_, called⟩ := call_reference at_f (looks_ends (s := s.tostore) (locals' := locals) (stack' := [.ref (.REF_STRUCT_ADDR address)]) (code := [.LOCAL_GET 0]) (rest := [.CALL owned]) (stack := []) (by looking [list]) body)
    obtain ⟨s', array, kept, later, held', spans, is_kept, _, called⟩ := does (under := []) ready held there object ⟨_, at_⟩ small (by simpa using called)
    obtain ⟨rfl, rfl⟩ := ends_done called
    cases leaves
    exact ⟨s', _, later, held', spans, rfl, .inr ⟨rfl, rfl⟩, by simpa using h⟩
  · rw [ite_eq_left (by simp [less, boolToU32])] at body
    obtain ⟨rfl, rfl⟩ := ends_done body
    cases leaves
    exact ⟨s, span, .same ready, held, ⟨_, at_⟩, rfl, .inl ⟨rfl, rfl, by omega⟩, by simpa using h⟩
rests_on owning_ends

/-- The place in the array of the item at the place in local 1. -/
def place_code (made : Listing) : List instr := [.LOCAL_GET 0, .STRUCT_GET none made.place 2, .LOCAL_GET 1, narrow, .BINOP (.inn .I32) (.int .ADD)]
def set_code (made : Listing) (base : typeidx) (owned : funcidx) (refusal : List instr) : List instr :=
  place_checked base refusal ++ (owning_code made owned (place_code made) ++ ([.LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (place_code made ++ [.LOCAL_GET 2, .ARRAY_SET made.items])))

/-- The function that writes an item does what the forms say of it. -/
theorem set_operates {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (listed : heap.Listed m) (some_item : item ≠ .nothing) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 3 ∧ gives.length = 0) (code : callee.CODE = .wasm ⟨place, [], set_code made base owned refusal⟩) (home : callee.MODULE = m)
    (refuses : heap.Refuses m refusal noSuchItem) (owns : heap.Owns m owned item) : heap.Operates m x "list_set" [.list item, .int, item] .nothing := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons list more =>
  cases more with | cons at_ more =>
  cases more with | @cons _ given _ _ _ _ written none =>
  cases none
  obtain ⟨v, rfl⟩ := list.single nofun
  obtain ⟨w, rfl⟩ := written.single some_item
  rcases at_.whole with ⟨p, word, rfl, rfl, holds⟩ | ⟨p, rfl⟩; rotate_left; · obtain ⟨where_, rfl⟩ := list.object; exact .inl (by rfl)
  obtain ⟨where_, struct_, kind, span, kept, items, rfl, rfl, there, object, at_struct, own_array, at_array, few, plain, count, room, shares, start, are⟩ := objects.list_ list
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR struct_), int64 word, w]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  have operates : state.operate "list_set" [.object where_, .int p, given] = if ¬ (0 ≤ p ∧ p < items.length) then (state, Language.Forms.noItem) else ({ state with objects := state.objects.set where_ (.list (items.set p.toNat given)) }, .value .nothing) := by
    simp only [State.operate, Language.Forms.outside, State.items, object]
  let locals : Locals := #[some (.ref (.REF_STRUCT_ADDR struct_)), some (int64 word), some w]
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) [] (place_checked base refusal ++ (owning_code made owned (place_code made) ++ ([.LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (place_code made ++ [.LOCAL_GET 2, .ARRAY_SET made.items])))) between inside := by simpa [set_code, locals] using body
  rcases checked_ends refuses ready holds (by simp [locals]) (by simp [locals]) at_struct body with ⟨low, high, is, body⟩ | ⟨out, s', exception, quiet, raised, rfl, rfl⟩
  · rw [ite_eq_right (by omega)] at operates
    by_cases big : items.length < Language.Forms.leastUnsaidLength
    · have small : items.length < 2 ^ 30 := big
      have placed : ∀ {now : Span} {source : arrayinst}, now.count = span.count → now.stop ≤ source.FIELDS.size → source.FIELDS.size < 2 ^ 32 → (now.start + word.toUInt32).toNat = now.start.toNat + p.toNat := fun {now source} same room few => by
        simp only [Span.stop, same] at room
        rw [UInt32.toNat_add, UInt64.toNat_toUInt32]; omega
      have runs : ∀ {s : store} {now : Span} {type} {stack}, s.STRUCTS[struct_]? = some ⟨type, now.fields⟩ → looks s locals stack (place_code made) = some (locals, number (.I32 (now.start + word.toUInt32)) :: stack) := fun at_ => by
        looking [place_code, locals, at_]
      obtain ⟨s1, now, later, held, ⟨kind', at_now⟩, same, how, body⟩ := owning_ends owns ready objects there object at_struct (by simp [locals]) (by omega) (runs at_struct) body
      have there1 := later.2.2.2.2 _ _ there
      obtain ⟨source, at_source, few', plain', room', count', start'⟩ := held.source there1 object ⟨_, at_now⟩
      obtain ⟨_, akind, blank, hold⟩ := listed _ _ known
      have body := looks_ends (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 1]) (locals' := locals) (stack := []) (stack' := [.ref (.REF_ARRAY_ADDR now.array)]) (by looking [locals, at_now]) body
      have body := looks_ends (runs at_now) body
      have body := looks_ends (code := [.LOCAL_GET 2]) (locals' := locals) (stack' := [w, number (.I32 (now.start + word.toUInt32)), .ref (.REF_ARRAY_ADDR now.array)]) (by looking [locals]) body
      have at_place := placed same room' few'
      have inside_ : (now.start + word.toUInt32).toNat < source.FIELDS.size := by rw [at_place]; simp only [Span.stop] at room'; omega
      have body := item_ends (rest := []) (stack := []) hold at_source inside_ body
      obtain ⟨rfl, rfl⟩ := ends_done body
      obtain ⟨later', held'⟩ := held.stored (items' := items.set p.toNat given) (count := now.count) (k := (now.start + word.toUInt32).toNat) later.1 there1 object at_now at_source (written.later later)
        (by rcases how with ⟨rfl, rfl, least⟩ | ⟨_, none⟩
            · exact least
            · rw [none]; exact Nat.zero_le _) inside_ (by simpa using count') room' (.inl (Nat.le_refl _)) fun i one found => by
          rw [at_place]
          by_cases here : i = p.toNat
          · subst here; rw [List.getElem?_set_self (by omega)] at found; cases found; exact .inl ⟨rfl, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm here)] at found; exact .inr ⟨by omega, found⟩
      have h := (gone [] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
      refine .inr ⟨_, later.trans later', by rw [operates]; exact held', .inl ⟨.nothing, [], by rw [operates], .nothing, ?_⟩⟩
      simp only [set_same at_now]
      exact h
    · exact .inl (by simp [State.outgrown, State.items, object, Nat.not_lt.mp big])
  · obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
    rw [ite_eq_left (by omega)] at operates
    exact .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr ⟨rfl, _, exception, by rw [operates]; rfl, raised, rfl⟩⟩
rests_on set_operates

/-! ### Adding to a list -/

/-- A list whose array is full gets a larger one. -/
def growing_code (made : Listing) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .RELOP (.inn .I32) (.int .EQ), .IF (._RESULT none)
    ([.LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .CONST (.I32 2), .BINOP (.inn .I32) (.int .MUL), .CONST (.I32 4), .BINOP (.inn .I32) (.int .ADD)] ++ (copy_code made 2 [.CONST (.I32 0)] ++
      [.LOCAL_GET 0, .LOCAL_GET 2, .STRUCT_SET made.place 1, .LOCAL_GET 0, .CONST (.I32 0), .STRUCT_SET made.place 3])) []]
theorem growing_ends {made : Listing} {objects : List Object} {s : Memory} {m : moduleinst} {locals : Locals} {place : Nat} {address : structaddr} {item : Ty} {items : List Value} {span : Span}
    (known : heap.lists.lookup item = some made) (listed : heap.Listed m) (ready : heap.ready s) (held : Held heap objects globals world s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items))
    (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩) (list : locals[0]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (size : 2 < locals.size) (small : span.count.toNat < 2 ^ 30) (free : span.shares.toNat ≤ span.count.toNat)
    (h : Within d (s, ⟨locals, m⟩) [] (growing_code made ++ rest) after outcome) :
    ∃ (s' : Memory) (array : arrayaddr) (shares : u32) (source : arrayinst) (locals' : Locals), heap.Later s s' ∧ Held heap objects globals world s' ∧ s'.spans address ⟨span.count, array, 0, shares⟩ ∧ shares.toNat ≤ span.count.toNat ∧
      s'.ARRAYS[array]? = some source ∧ span.count.toNat < source.FIELDS.size ∧ locals'[0]? = locals[0]? ∧ locals'[1]? = locals[1]? ∧ Within d (s', ⟨locals', m⟩) [] rest after outcome := by
  obtain ⟨source, at_source, few, plain, room, count, start⟩ := held.source there object ⟨_, at_⟩
  have zero : span.start = 0 := by
    rcases start with zero | all
    · exact zero
    · rw [← UInt32.toNat_inj]; simp only [Span.stop] at room; show _ = 0; omega
  have length : (UInt32.ofNat source.FIELDS.size).toNat = source.FIELDS.size := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt few
  have h := looks_ends (s := s.tostore) (locals := locals) (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .RELOP (.inn .I32) (.int .EQ)]) (stack := []) (locals' := locals)
    (stack' := [number (.I32 (boolToU32 (decide (span.count = UInt32.ofNat source.FIELDS.size))))]) (by looking [list, at_, at_source]) (by simpa [growing_code] using h)
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  by_cases full : span.count = UInt32.ofNat source.FIELDS.size
  · rw [ite_eq_right (by simp [full, boolToU32])] at body
    have whole : span.count.toNat = source.FIELDS.size := by rw [full, length]
    have typing := listed.known ready known there at_
    obtain ⟨_, akind, blank, holds⟩ := listed _ _ known
    have more : (UInt32.ofNat source.FIELDS.size * 2 + 4).toNat = source.FIELDS.size * 2 + 4 := by
      have two : (2 : UInt32).toNat = 2 := rfl
      have four : (4 : UInt32).toNat = 4 := rfl
      rw [UInt32.toNat_add, UInt32.toNat_mul, length, two, four]
      omega
    have body := looks_ends (s := s.tostore) (locals := locals) (locals' := locals) (stack := []) (stack' := [number (.I32 (UInt32.ofNat source.FIELDS.size * 2 + 4))])
      (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .CONST (.I32 2), .BINOP (.inn .I32) (.int .MUL), .CONST (.I32 4), .BINOP (.inn .I32) (.int .ADD)]) (by looking [list, at_, at_source]) (by simpa using body)
    obtain ⟨fields, long, plain', are, body⟩ := copied_ends (l := 2) (n := UInt32.ofNat source.FIELDS.size * 2 + 4) (locals := locals) (offset := [.CONST (.I32 0)]) holds list (by decide) size at_ at_source few plain room (by omega)
      (fun s' stack now same => by looking [zero]) (by simpa only [List.append_assoc] using body)
    let s1 : store := { s.tostore with ARRAYS := s.ARRAYS ++ #[⟨akind, fields⟩] }
    have inside_s := (Array.getElem?_eq_some_iff.mp at_).1
    let locals1 : Locals := locals.set! (2 : localidx).toNat (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size)))
    have list1 : locals1[0]? = some (some (.ref (.REF_STRUCT_ADDR address))) := (set_else (by decide)).trans list
    have array1 : locals1[2]? = some (some (.ref (.REF_ARRAY_ADDR s.ARRAYS.size))) := set_there size
    have body : Within d (s1, ⟨locals1, m⟩) [] _ between inside := body
    have body := list_put (v := .ref (.REF_ARRAY_ADDR s.ARRAYS.size)) (code := [.LOCAL_GET 0, .LOCAL_GET 2]) (s := s1) typing at_ (by looking [list1, array1]) body
    have body := list_put (v := number (.I32 0)) (code := [.LOCAL_GET 0, .CONST (.I32 0)]) typing (set_there inside_s) (by looking [list1]) body
    obtain ⟨rfl, rfl⟩ := ends_done body
    cases leaves
    obtain ⟨later, held⟩ := held.moved (kind := akind) ready there object at_ at_source (by omega) (by omega) plain' are
    refine ⟨_, s.ARRAYS.size, 0, ⟨akind, fields⟩, locals1, later, held, ⟨type, set_there inside_s⟩, Nat.zero_le _, by simp, by simp only; omega, set_else (by decide), set_else (by decide), ?_⟩
    simpa [Span.fields, zero, Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, s1, pushed, vals_to_instrs] using h
  · rw [ite_eq_left (by simp [full, boolToU32])] at body
    obtain ⟨rfl, rfl⟩ := ends_done body
    cases leaves
    have apart : span.count.toNat ≠ source.FIELDS.size := fun same => full (by rw [← UInt32.toNat_inj, length, same])
    simp only [Span.stop] at room
    exact ⟨s, span.array, span.shares, source, locals, .same ready, held, ⟨type, by rw [← zero]; exact at_⟩, free, at_source, by omega, rfl, rfl, by simpa using h⟩
rests_on growing_ends

def add_code (made : Listing) (owned : funcidx) : List instr :=
  owning_code made owned [.LOCAL_GET 0, .STRUCT_GET none made.place 0] ++ (growing_code made ++
    [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .LOCAL_GET 1, .ARRAY_SET made.items,
     .LOCAL_GET 0, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 1), .BINOP (.inn .I32) (.int .ADD), .STRUCT_SET made.place 0])

/-- The function that adds an item does what the forms say of it. -/
theorem add_operates {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (listed : heap.Listed m) (some_item : item ≠ .nothing) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 2 ∧ gives.length = 0) (code : callee.CODE = .wasm ⟨place, [l], add_code made owned⟩) (blank_l : default_val l.t = some empty) (home : callee.MODULE = m)
    (owns : heap.Owns m owned item) : heap.Operates m x "list_add" [.list item, item] .nothing := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons list more =>
  cases more with | @cons _ given _ _ _ _ written none =>
  cases none
  obtain ⟨v, rfl⟩ := list.single nofun
  obtain ⟨w, rfl⟩ := written.single some_item
  obtain ⟨where_, struct_, kind, span, kept, items, rfl, rfl, there, object, at_struct, own_array, at_array, few, plain, count, room, shares, start, are⟩ := objects.list_ list
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR struct_), w]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  have operates : state.operate "list_add" [.object where_, given] = ({ state with objects := state.objects.set where_ (.list (items ++ [given])) }, .value .nothing) := by
    simp only [State.operate, Language.Forms.outside, State.items, object]
  let locals : Locals := #[some (.ref (.REF_STRUCT_ADDR struct_)), some w, some empty]
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) [] (add_code made owned) between inside := by simpa [locals, blank_l] using body
  by_cases big : items.length < Language.Forms.leastUnsaidLength
  · have small : items.length < 2 ^ 30 := big
    obtain ⟨s1, now, later, held, ⟨kind1, at_now⟩, same, how, body⟩ := owning_ends owns ready objects there object at_struct (by simp [locals]) (by omega) (k := span.count) (by looking [locals, at_struct]) body
    have there1 := later.2.2.2.2 _ _ there
    obtain ⟨s2, array, shares2, source, locals2, later2, held, ⟨kind2, at_two⟩, free, at_source, open_, list2, item2, body⟩ := growing_ends known listed later.1 held there1 object at_now (by simp [locals]) (by simp [locals]) (by rw [same]; omega)
      (by rcases how with ⟨_, rfl, least⟩ | ⟨_, none⟩
          · exact least
          · rw [none]; exact Nat.zero_le _) body
    have there2 := later2.2.2.2.2 _ _ there1
    rw [same] at at_two free open_
    have list2 : locals2[0]? = some (some (.ref (.REF_STRUCT_ADDR struct_))) := list2
    have item2 : locals2[1]? = some (some w) := item2
    obtain ⟨_, akind, blank, hold⟩ := listed _ _ known
    have typing := listed.known later2.1 known there2 at_two
    have body := looks_ends (s := s2.tostore) (locals := locals2) (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .LOCAL_GET 1]) (locals' := locals2) (stack := []) (stack' := [w, number (.I32 span.count), .ref (.REF_ARRAY_ADDR array)])
      (by looking [list2, item2, at_two]) body
    have body := item_ends (stack := []) hold at_source open_ body
    have body := list_put (v := number (.I32 (span.count + 1))) (code := [.LOCAL_GET 0, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 1), .BINOP (.inn .I32) (.int .ADD)]) (locals := locals2) (s := { s2.tostore with ARRAYS := s2.ARRAYS.set! array ⟨source.TYPE, source.FIELDS.set! span.count.toNat (.val w)⟩ }) typing at_two (by looking [list2, at_two]) body
    obtain ⟨rfl, rfl⟩ := ends_done body
    have next : (span.count + 1).toNat = span.count.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt32).toNat = 1 := rfl; omega)
    obtain ⟨later3, held⟩ := held.stored (items' := items ++ [given]) (count := span.count + 1) (k := span.count.toNat) later2.1 there2 object at_two at_source ((written.later later).later later2) free open_
      (by rw [next, count]; simp) (by rw [next]; show 0 + _ ≤ _; omega) (.inr (Nat.lt_of_le_of_lt free open_)) fun i one found => by
        show (0 + i = _ ∧ _) ∨ (0 + i ≠ _ ∧ _)
        by_cases here : i = items.length
        · subst here; simp at found; exact .inl ⟨by omega, found.symm⟩
        · have := (List.getElem?_eq_some_iff.mp found).1
          simp only [List.length_append, List.length_singleton] at this
          rw [List.getElem?_append_left (by omega)] at found
          exact .inr ⟨by omega, found⟩
    have h := (gone [] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
    refine .inr ⟨_, (later.trans later2).trans later3, by rw [operates]; exact held, .inl ⟨.nothing, [], by rw [operates], .nothing, ?_⟩⟩
    simpa [Span.fields] using h
  · exact .inl (by simp [State.outgrown, State.items, object, Nat.not_lt.mp big])
rests_on add_operates

/-! ### The last item taken off -/

def taking_code (made : Listing) (refusal : List instr) (down : u32) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .TESTOP (.inn .I32) .EQZ, .IF (._RESULT none) refusal [],
   .LOCAL_GET 0, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 down), .BINOP (.inn .I32) (.int .ADD), .STRUCT_SET made.place 0,
   .LOCAL_GET 0, .STRUCT_GET none made.place 1, .LOCAL_GET 0, .STRUCT_GET none made.place 2, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .BINOP (.inn .I32) (.int .ADD), .ARRAY_GET none made.items]
def pop_code (made : Listing) (refusal : List instr) : List instr := taking_code made refusal 4294967295

/-- The function that takes a list's last item off does what the forms say of it. -/
theorem pop_operates {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (listed : heap.Listed m) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 1 ∧ gives.length = 1) (code : callee.CODE = .wasm ⟨place, [], pop_code made refusal⟩) (home : callee.MODULE = m)
    (refuses : heap.Refuses m refusal noItemLeft) : heap.Operates m x "list_pop" [.list item] item := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons list none =>
  cases none
  obtain ⟨v, rfl⟩ := list.single nofun
  obtain ⟨where_, struct_, kind, span, source, items, rfl, rfl, there, object, at_struct, own_array, at_source, few, plain, count, room, shares, start, are⟩ := objects.list_ list
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR struct_)]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  have operates : state.operate "list_pop" [.object where_] = match items.getLast? with
      | some last => ({ state with objects := state.objects.set where_ (.list items.dropLast) }, .value last)
      | none => (state, Language.Forms.noneLeft) := by
    simp only [State.operate, Language.Forms.outside, State.items, object]
    cases items.getLast? <;> rfl
  let locals : Locals := #[some (.ref (.REF_STRUCT_ADDR struct_))]
  /- the kernel counts such a number down one by one where it meets it -/
  obtain ⟨down, is_down⟩ : ∃ down : u32, down = 4294967295 := ⟨_, rfl⟩
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) [] (taking_code made refusal down) between inside := by simpa [locals, pop_code, ← is_down] using body
  have body := looks_ends (s := s.tostore) (locals := locals) (locals' := locals) (stack := []) (stack' := [number (.I32 (boolToU32 (decide (span.count = 0))))])
    (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 0, .TESTOP (.inn .I32) .EQZ]) (by looking [locals, at_struct]; rfl) (by simpa [taking_code] using body)
  obtain ⟨mid, ending, given, chosen, leaves, body⟩ := choice_ends body
  by_cases none_left : span.count = 0
  · rw [ite_eq_right (by simp [none_left, boolToU32])] at chosen
    obtain ⟨s', exception, quiet, raised, rfl, rfl⟩ := refuses ready chosen
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_thrown body
    obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
    have empty : items = [] := List.length_eq_zero_iff.mp (by rw [← count, none_left]; rfl)
    subst empty
    exact .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr ⟨rfl, _, exception, by rw [operates]; rfl, raised, rfl⟩⟩
  rw [ite_eq_left (by simp [none_left, boolToU32])] at chosen
  obtain ⟨rfl, rfl⟩ := ends_done chosen
  cases leaves
  have some_left : span.count.toNat ≠ 0 := fun is => none_left (UInt32.toNat_inj.mp is)
  have next : (span.count + down).toNat = items.length - 1 := by
    have : down.toNat = 4294967295 := by rw [is_down]; simp
    have := span.count.toNat_lt
    rw [UInt32.toNat_add]; omega
  obtain ⟨last, is_last⟩ : ∃ last, items[items.length - 1]? = some last := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ends_so : items.getLast? = some last := by rw [List.getLast?_eq_getElem?]; exact is_last
  rw [ends_so] at operates
  obtain ⟨v, at_v, good⟩ := are _ _ is_last
  have typing := listed.known ready known there at_struct
  have body := list_put (v := number (.I32 (span.count + down))) (code := [.LOCAL_GET 0, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .CONST (.I32 down), .BINOP (.inn .I32) (.int .ADD)]) (locals := locals) (s := s.tostore) typing at_struct (by looking [locals, at_struct]) (by simpa using body)
  obtain ⟨later, held⟩ := objects.popped ready there object at_struct next
  have at_two : (s.STRUCTS.set! struct_ ⟨kind, { span with count := span.count + down }.fields⟩)[struct_]? = some ⟨kind, { span with count := span.count + down }.fields⟩ := set_there (Array.getElem?_eq_some_iff.mp at_struct).1
  have at_two' := at_two
  simp only [Array.set!_eq_setIfInBounds, Span.fields] at at_two'
  have at_last : (span.start + (span.count + down)).toNat = span.start.toNat + (items.length - 1) := by
    simp only [Span.stop] at room
    rw [UInt32.toNat_add, next]; omega
  have fetched : source.FIELDS[(span.start + (span.count + down)).toNat]? = some (.val v) := by rw [at_last]; exact at_v
  have body := looks_ends (rest := []) (s := { s.tostore with STRUCTS := s.STRUCTS.set! struct_ ⟨kind, { span with count := span.count + down }.fields⟩ }) (locals := locals) (locals' := locals) (stack := []) (stack' := [v])
    (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .LOCAL_GET 0, .STRUCT_GET none made.place 2, .LOCAL_GET 0, .STRUCT_GET none made.place 0, .BINOP (.inn .I32) (.int .ADD), .ARRAY_GET none made.items])
    (by looking [locals, at_two', at_source, -UInt32.toNat_add, fetched]) (by simpa [Span.fields] using body)
  obtain ⟨rfl, rfl⟩ := ends_done body
  refine .inr ⟨_, later, by rw [operates]; exact held, .inl ⟨last, [v], by rw [operates], good.later later, ?_⟩⟩
  exact (gone [v] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
rests_on pop_operates
end Language.Wasm

