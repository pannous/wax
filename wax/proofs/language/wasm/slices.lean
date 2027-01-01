/- The function that takes a slice of a list: the new list reads the items in the array of the one it is taken from, which
   from then on knows how far the slice reads in it. -/
import helpers
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Object)

variable {functions : Array funcinst} {heap : Heap functions}

/-- A list that knows more of its array for shared: every object is what it was. -/
theorem Held.reshared {objects : List Object} {s : Memory} {address : structaddr} {place : Nat} {item : Ty} {items : List Value} {span : Span} {source : arrayinst} {shares : u32}
    (held : Held heap objects globals world s) (ready : heap.ready s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items)) (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (at_source : s.ARRAYS[span.array]? = some source) (more : span.shares.toNat ≤ shares.toNat) (inside : shares.toNat ≤ source.FIELDS.size) :
    let after : Memory := { s with STRUCTS := s.STRUCTS.set! address ⟨type, { span with shares }.fields⟩ }
    heap.Later s after ∧ Held heap objects globals world after := by
  intro after
  have spans : s.spans address span := ⟨type, at_⟩
  have later : heap.Later s after := struct_later (kept := ⟨type, span.fields⟩) ready (List.mem_of_getElem? there) at_ _
  have new : after.spans address { span with shares } := ⟨type, set_there (Array.getElem?_eq_some_iff.mp at_).1⟩
  have same : objects.set place (.list items) = objects := by
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp object
    rw [← is]; exact List.set_getElem_self low
  refine ⟨later, ?_⟩
  rw [← same]
  refine held.relisted ready later rfl rfl (fun _ is => is.as rfl rfl) there (fun other no => set_else (Ne.symm no)) (fun array own => ⟨own, fun kept is => ⟨kept, is, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩) new ?_ ?_
  · cases held.shaped _ _ _ object there with | list spans' own kept few plain count room shares' start holds =>
    cases spans.one spans'
    cases at_source.symm.trans kept
    exact .list new own kept few plain count (by simpa [Span.stop] using room) inside (start.imp id fun all => by show shares.toNat = _; omega) fun i value found =>
      let ⟨v, at_v, good⟩ := holds i value found; ⟨v, at_v, good.later later⟩
  · intro other b t second no at_other is_second same
    have ⟨x, y, z⟩ := held.apart _ _ _ _ _ _ _ _ no at_other there is_second spans same
    refine ⟨Nat.le_trans x more, y, fun now is => ?_⟩
    have is : s.ARRAYS[second.array]? = some now := is
    cases ((congrArg (s.ARRAYS[·]?) same).symm.trans is).symm.trans at_source
    refine (z _ is).imp id fun all => ?_
    show shares.toNat = _; omega

theorem less64 (a b : u64) : binopTyped (.inn .I64) (.int .SUB) (.I64 a) (.I64 b) = [.I64 (a - b)] := rfl
theorem either32 (a b : Bool) : binopTyped (.inn .I32) (.int .OR) (.I32 (boolToU32 a)) (.I32 (boolToU32 b)) = [.I32 (boolToU32 (a || b))] := by cases a <;> cases b <;> rfl

/-- A place or a length that goes past the list is refused. -/
def range_checked (base : typeidx) (refusal : List instr) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none base 0, widen, .LOCAL_GET 1, .RELOP (.inn .I64) (.int (.LT .U)), .LOCAL_GET 0, .STRUCT_GET none base 0, widen, .LOCAL_GET 1, .BINOP (.inn .I64) (.int .SUB), .LOCAL_GET 2, .RELOP (.inn .I64) (.int (.LT .U)),
   .BINOP (.inn .I32) (.int .OR), .IF (._RESULT none) refusal []]
/-- The place in the array where the slice starts, and the one after its last item. -/
def slice_start (made : Listing) : List instr := [.LOCAL_GET 0, .STRUCT_GET none made.place 2, .LOCAL_GET 1, narrow, .BINOP (.inn .I32) (.int .ADD)]
def slice_stop (made : Listing) : List instr := slice_start made ++ [.LOCAL_GET 2, narrow, .BINOP (.inn .I32) (.int .ADD)]
def slice_code (made : Listing) (base : typeidx) (refusal : List instr) : List instr :=
  range_checked base refusal ++ ([.LOCAL_GET 0, .STRUCT_GET none made.place 3] ++ (slice_stop made ++ (.RELOP (.inn .I32) (.int (.LT .U)) :: .IF (._RESULT none) (([.LOCAL_GET 0] ++ slice_stop made) ++ [.STRUCT_SET made.place 3]) [] ::
    ([.LOCAL_GET 2, narrow, .LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (slice_start made ++ [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .STRUCT_NEW made.place])))))

/-- How far a list may be sliced: from one of its places or its end on, no more items than there are left. -/
theorem range_word (ready : heap.ready s) (from_holds : heap.holds s one p) (count_holds : heap.holds s two q) (few : count < 2 ^ 32) :
    (¬ (count < one.toNat ∨ (count - one.toNat) < two.toNat) ↔ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ count) ∧ (¬ (count < one.toNat ∨ (count - one.toNat) < two.toNat) → p = one.toNat ∧ q = two.toNat) := by
  have key : ∀ {w : u64} {n : Int}, heap.holds s w n → (w.toNat ≤ count ↔ 0 ≤ n ∧ n ≤ count) ∧ (w.toNat ≤ count → n = w.toNat) := fun {w n} holds => by
    by_cases edge : count + 1 < 2 ^ 32
    · have ⟨a, b⟩ := place_word ready holds (Nat.le_of_lt edge)
      exact ⟨⟨fun h => by have := a.mp (by omega); omega, fun h => by have := a.mpr (by omega); omega⟩, fun h => b (by omega)⟩
    · have ⟨a, b⟩ := place_word ready holds (Nat.le_of_lt few)
      have small : ∀ {v : u64}, v.toNat = count → v.toBitVec.toInt = count ∧ Small v.toBitVec.toInt := fun {v} is => by
        have is : v.toBitVec.toInt = v.toNat := by rw [BitVec.toInt_eq_toNat_of_lt (by have : v.toBitVec.toNat = v.toNat := rfl; omega)]; rfl
        exact ⟨by omega, by rw [is]; constructor <;> omega⟩
      have last : w.toNat = count ↔ n = count := by
        constructor
        · intro is
          have ⟨as, small⟩ := small is
          exact ((heap.small ready small).mp holds).symm.trans as
        · intro is
          have whole : (UInt64.ofNat count).toNat = count := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have ⟨as, small⟩ := small whole
          rw [(heap.one_word ready holds ((heap.small ready small).mpr as)).mpr is]; exact whole
      constructor
      · constructor <;> intro h
        · rcases Nat.lt_or_eq_of_le h with x | x
          · have := a.mp x; omega
          · have := last.mp x; omega
        · by_cases e : n = count
          · have := last.mpr e; omega
          · have := a.mpr (by omega); omega
      · intro h
        rcases Nat.lt_or_eq_of_le h with x | x
        · exact b x
        · have := last.mp x; omega
  have ⟨a, b⟩ := key from_holds
  have ⟨c, d⟩ := key count_holds
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨b (by omega), d (by omega)⟩⟩
  · have := b (by omega); have := d (by omega); omega
  · have := b (a.mpr (by omega)); have := d (c.mpr (by omega)); omega

/-- The function that takes a slice does what the forms say of it. The new list may be one whose items may be missing where the old one's may not. -/
theorem slice_operates {made : Listing} {callee : funcinst} (known : heap.lists.lookup item = some made) (wide : wider = item ∨ item.refers = true ∧ wider = .optional item) (held_as : heap.holder (.list wider) = some made.place) (listed : heap.Listed m) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 3 ∧ gives.length = 1) (code : callee.CODE = .wasm ⟨place, [], slice_code made base refusal⟩) (home : callee.MODULE = m)
    (refuses : heap.Refuses m refusal noSuchItem) : heap.Operates m x "list_slice" [.list item, .int, .int] (.list wider) := by
  have widened {s : Memory} {value : Value} {vs : List val} (stands : Stands heap s item value vs) : Stands heap s wider value vs := by
    rcases wide with rfl | ⟨refers, rfl⟩
    · exact stands
    · obtain ⟨_, rfl⟩ := stands.reference refers; exact .present refers stands
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons list more =>
  cases more with | cons at_ more =>
  cases more with | cons long none =>
  cases none
  obtain ⟨v, rfl⟩ := list.single nofun
  rcases at_.whole with ⟨p, one, rfl, rfl, from_holds⟩ | ⟨p, rfl⟩; rotate_left
  · obtain ⟨where_, rfl⟩ := list.object; rcases long.whole with ⟨q, two, rfl, rfl, _⟩ | ⟨q, rfl⟩ <;> exact .inl (by rfl)
  rcases long.whole with ⟨q, two, rfl, rfl, count_holds⟩ | ⟨q, rfl⟩; rotate_left; · obtain ⟨where_, rfl⟩ := list.object; exact .inl (by rfl)
  obtain ⟨where_, struct_, kind, span, source, items, rfl, rfl, there, object, at_struct, own_array, at_source, few, plain, count, room, shares, start, are⟩ := objects.list_ list
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR struct_), int64 one, int64 two]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  have operates : state.operate "list_slice" [.object where_, .int p, .int q] = if 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ items.length then state.made (.list ((items.drop p.toNat).take q.toNat)) else (state, Language.Forms.noItem) := by
    simp only [State.operate, Language.Forms.outside, State.items, object]
  let locals : Locals := #[some (.ref (.REF_STRUCT_ADDR struct_)), some (int64 one), some (int64 two)]
  have ⟨among, are_words⟩ := range_word ready from_holds count_holds span.count.toNat_lt
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) [] (slice_code made base refusal) between inside := by simpa [locals] using body
  have below : ∀ (n : u32), n.toUInt64.toNat = n.toNat := fun n => by simp
  have body := looks_ends (s := s.tostore) (locals := locals) (locals' := locals) (stack := []) (stack' := [number (.I32 (boolToU32 (decide (span.count.toNat < one.toNat) || decide ((span.count.toUInt64 - one).toNat < two.toNat))))])
    (code := (range_checked base refusal).dropLast) (by looking [range_checked, locals, at_struct, less64, either32, -UInt64.toNat_sub]) (by simpa [slice_code, range_checked] using body)
  obtain ⟨mid, ending, given, chosen, leaves, body⟩ := choice_ends body
  have left_over : one.toNat ≤ span.count.toNat → (span.count.toUInt64 - one).toNat = span.count.toNat - one.toNat := fun low => by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using low)]; simp
  have refused : (decide (span.count.toNat < one.toNat) || decide ((span.count.toUInt64 - one).toNat < two.toNat)) = true ↔ span.count.toNat < one.toNat ∨ span.count.toNat - one.toNat < two.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases low : one.toNat ≤ span.count.toNat
    · rw [left_over low]
    · exact ⟨fun _ => .inl (by omega), fun _ => .inl (by omega)⟩
  by_cases out : span.count.toNat < one.toNat ∨ span.count.toNat - one.toNat < two.toNat
  · rw [refused.mpr out, ite_eq_right (by decide)] at chosen
    obtain ⟨s', exception, quiet, raised, rfl, rfl⟩ := refuses ready chosen
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_thrown body
    obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
    rw [ite_eq_right (by rw [← count]; exact fun is => among.mpr (by omega) out)] at operates
    exact .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr ⟨rfl, _, exception, by rw [operates]; rfl, raised, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := are_words out
  rw [Bool.eq_false_iff.mpr (fun is => out (refused.mp is)), ite_eq_left (by decide)] at chosen
  obtain ⟨rfl, rfl⟩ := ends_done chosen
  cases leaves
  rw [ite_eq_left (by omega)] at operates
  simp only [Span.stop] at room
  have first : (span.start + one.toUInt32).toNat = span.start.toNat + one.toNat := by rw [UInt32.toNat_add, UInt64.toNat_toUInt32]; omega
  have items_count : two.toUInt32.toNat = two.toNat := by rw [UInt64.toNat_toUInt32]; omega
  have stop : (span.start + one.toUInt32 + two.toUInt32).toNat = span.start.toNat + one.toNat + two.toNat := by rw [UInt32.toNat_add, first, items_count]; omega
  have stops : ∀ {s : store} {stack : List val}, s.STRUCTS[struct_]? = some ⟨kind, span.fields⟩ → looks s locals stack (slice_stop made) = some (locals, number (.I32 (span.start + one.toUInt32 + two.toUInt32)) :: stack) := fun there => by
    looking [slice_stop, slice_start, locals, there]
  have body := looks_ends (s := s.tostore) (locals := locals) (locals' := locals) (stack := []) (code := [.LOCAL_GET 0, .STRUCT_GET none made.place 3]) (stack' := [number (.I32 span.shares)]) (by looking [locals, at_struct]) (by simpa using body)
  have body := looks_ends (stops at_struct) body
  have body := looks_ends (s := s.tostore) (locals := locals) (locals' := locals) (code := [.RELOP (.inn .I32) (.int (.LT .U))]) (stack := [number (.I32 (span.start + one.toUInt32 + two.toUInt32)), number (.I32 span.shares)]) (stack' := [number (.I32 (boolToU32 (decide (span.shares.toNat < (span.start + one.toUInt32 + two.toUInt32).toNat))))]) (by looking [-UInt32.toNat_add]) (by simpa [pushed, vals_to_instrs] using body)
  obtain ⟨s1, now, later, held, at_now, same, longer, whole, body⟩ : ∃ (s1 : Memory) (now : u32), heap.Later s s1 ∧ Held heap state.objects state.globals state.world s1 ∧ s1.STRUCTS[struct_]? = some ⟨kind, { span with shares := now }.fields⟩ ∧ s1.ARRAYS = s.ARRAYS ∧
      span.start.toNat + one.toNat + two.toNat ≤ now.toNat ∧ now.toNat ≤ source.FIELDS.size ∧ Within lower (s1, ⟨locals, callee.MODULE⟩) [] ([.LOCAL_GET 2, narrow, .LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (slice_start made ++ [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN, .STRUCT_NEW made.place])) between inside := by
    obtain ⟨mid, ending, given, chosen, leaves, body⟩ := choice_ends body
    by_cases less : span.shares.toNat < (span.start + one.toUInt32 + two.toUInt32).toNat
    · rw [ite_eq_right (by simp [-UInt32.toNat_add, less, boolToU32])] at chosen
      have chosen := list_put (s := s.tostore) (locals := locals) (v := number (.I32 (span.start + one.toUInt32 + two.toUInt32))) (code := [.LOCAL_GET 0] ++ slice_stop made) (listed.known ready known there at_struct) at_struct
        (by have := stops (stack := [.ref (.REF_STRUCT_ADDR struct_)]) at_struct; simpa [looks, straight, locals] using this) (by simpa using chosen)
      obtain ⟨rfl, rfl⟩ := ends_done chosen
      cases leaves
      obtain ⟨later, held⟩ := objects.reshared (shares := span.start + one.toUInt32 + two.toUInt32) ready there object at_struct at_source (by omega) (by omega)
      exact ⟨_, _, later, held, set_there (Array.getElem?_eq_some_iff.mp at_struct).1, rfl, by omega, by omega, by simpa [Span.fields] using body⟩
    · rw [ite_eq_left (by simp [-UInt32.toNat_add, less, boolToU32])] at chosen
      obtain ⟨rfl, rfl⟩ := ends_done chosen
      cases leaves
      exact ⟨s, span.shares, .same ready, objects, at_struct, rfl, by omega, shares, by simpa using body⟩
  obtain ⟨⟨type, fields, at_type, in_module, expands, four, plain_fields⟩, _⟩ := listed _ _ known
  have length : (UInt32.ofNat source.FIELDS.size).toNat = source.FIELDS.size := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt few
  let slice : Span := ⟨two.toUInt32, span.array, span.start + one.toUInt32, UInt32.ofNat source.FIELDS.size⟩
  have at_source1 : s1.ARRAYS[span.array]? = some source := same ▸ at_source
  have body := looks_ends (s := s1.tostore) (locals := locals) (locals' := locals) (stack := []) (stack' := [number (.I32 slice.shares), number (.I32 slice.start), .ref (.REF_ARRAY_ADDR slice.array), number (.I32 slice.count)])
    (code := [.LOCAL_GET 2, narrow, .LOCAL_GET 0, .STRUCT_GET none made.place 1] ++ (slice_start made ++ [.LOCAL_GET 0, .STRUCT_GET none made.place 1, .ARRAY_LEN])) (rest := [.STRUCT_NEW made.place])
    (by looking [locals, slice_start, at_now, at_source1, slice]) (by simpa using body)
  have body := struct_ends (stack := []) (vs := [number (.I32 slice.shares), number (.I32 slice.start), .ref (.REF_ARRAY_ADDR slice.array), number (.I32 slice.count)]) in_module expands plain_fields four.symm body
  obtain ⟨rfl, rfl⟩ := ends_done body
  have there1 := later.2.2.2.2 _ _ there
  have next := object_later (new := ⟨type, slice.fields⟩) (type := .list wider) later.1 held_as at_type
  have at_new : (s1.STRUCTS ++ #[⟨type, slice.fields⟩])[s1.STRUCTS.size]? = some ⟨type, slice.fields⟩ := by simp
  have own1 := held.own_array there1 ⟨_, at_now⟩
  have made_ := held.made (entry := (s1.STRUCTS.size, .list wider)) (object := .list ((items.drop one.toNat).take two.toNat)) next rfl rfl (fun entry member => let ⟨_, _, _, there, _⟩ := heap.placed later.1 entry member; kept_grown there) (fun array member => ⟨member, rfl⟩)
    (.list (span := slice) (held := source) ⟨type, at_new⟩ own1 at_source1 few plain (by show two.toUInt32.toNat = _; simp; omega) (by show (span.start + one.toUInt32).toNat + two.toUInt32.toNat ≤ _; omega) (by show (UInt32.ofNat _).toNat ≤ _; omega) (.inr length) fun i value is => by
      have low := (List.getElem?_eq_some_iff.mp is).1
      simp only [List.length_take, List.length_drop] at low
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at is
      obtain ⟨v, at_v, stands⟩ := are _ _ is
      exact ⟨v, by show source.FIELDS[(span.start + one.toUInt32).toNat + i]? = _; rw [first, Nat.add_assoc]; exact at_v, widened ((stands.later later).later next)⟩)
    (fun _ is => is.as rfl rfl) (fun {_ span'} _ is address other second member spans same => by
      obtain rfl : span' = slice := is.one ⟨type, at_new⟩
      obtain ⟨place, at_other⟩ := List.getElem?_of_mem member
      have within : second.stop ≤ source.FIELDS.size ∧ span.start.toNat + one.toNat + two.toNat ≤ second.shares.toNat := by
        have inside := (List.getElem?_eq_some_iff.mp at_other).1
        rw [held.size] at inside
        have shaped := held.shaped _ _ _ (List.getElem?_eq_getElem inside) at_other
        generalize state.objects[place] = object at shaped
        cases shaped with | list spans' own' kept' _ _ _ room' =>
        cases spans.one spans'
        rw [same] at kept'
        cases at_source1.symm.trans kept'
        refine ⟨room', ?_⟩
        by_cases here : place = where_
        · subst here
          cases there1.symm.trans at_other
          cases spans.one ⟨_, at_now⟩
          exact longer
        · have := (held.apart _ _ _ _ _ _ _ _ here at_other there1 spans ⟨_, at_now⟩ same).2.1
          simp only [Span.stop] at this; omega
      refine ⟨by show _ ≤ (UInt32.ofNat _).toNat; omega, by show (span.start + one.toUInt32).toNat + two.toUInt32.toNat ≤ _; omega, fun kept is => ?_⟩
      have is : s1.ARRAYS[second.array]? = some kept := is
      rw [same] at is
      cases at_source1.symm.trans is
      exact .inr length)
  have h := (gone [.ref (.REF_STRUCT_ADDR s1.STRUCTS.size)] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
  refine .inr ⟨_, later.trans next, by rw [operates]; exact made_, .inl ⟨.object state.objects.length, _, by rw [operates]; rfl, ?_, h⟩⟩
  exact .list (by rw [← held.size]; simp)
rests_on slice_operates
end Language.Wasm
