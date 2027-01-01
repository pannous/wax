/- Check 1 of a block, the headers of its types: the kernel's `headers_checked`. -/
import positive
import expanding
import enrolling
import bounds
import beside
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- A case and a type as they are written, and the block of them. -/
def WritesCase (objects : List Object) (case : Term) (value : Value) : Prop := ∃ address name type, value = .object address ∧ objects[address]? = some (.record "WrittenCase" [("name", .text name), ("type", type)]) ∧ Held objects case type
def WritesType (objects : List Object) (type : WrittenType) (value : Value) : Prop := ∃ address name x cases, value = .object address ∧
  objects[address]? = some (.record "BlockType" [("name", .text name), ("type", x), ("cases", cases)]) ∧ Held objects type.type x ∧ Each objects (WritesCase objects) type.cases cases
def Writes (objects : List Object) (block : WrittenBlock) (value : Value) : Prop := ∃ address levels list, value = .object address ∧
  objects[address]? = some (.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", list)]) ∧ Each objects (WritesType objects) block.types list
theorem WritesCase.seen {objects others : List Object} {case : Term} {value : Value} (sees : Sees objects others) (h : WritesCase objects case value) : WritesCase others case value := by
  obtain ⟨address, name, type, rfl, there, held⟩ := h; exact ⟨address, name, type, rfl, sees there (by nofun), held.seen sees⟩
theorem WritesType.seen {objects others : List Object} {type : WrittenType} {value : Value} (sees : Sees objects others) (h : WritesType objects type value) : WritesType others type value := by
  obtain ⟨address, name, x, cases, rfl, there, held, all⟩ := h; exact ⟨address, name, x, cases, rfl, sees there (by nofun), held.seen sees, all.seen sees fun _ _ => WritesCase.seen sees⟩
theorem Writes.seen {objects others : List Object} {block : WrittenBlock} {value : Value} (sees : Sees objects others) (h : Writes objects block value) : Writes others block value := by
  obtain ⟨address, levels, list, rfl, there, all⟩ := h; exact ⟨address, levels, list, rfl, sees there (by nofun), all.seen sees fun _ _ => WritesType.seen sees⟩

theorem Beside.ranked {depth : Nat} {held : List (Nat × Object)} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (less : Below world depth) (shares : state.globals = s.shared)
    (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "level_of (Checker, Term) -> Level") [.object s.checker, x] state (ComesBeside world types s held state fun types _ value => ∃ level, value = Level.held level ∧ Ranks world (typedBy types) term level) :=
  h.goes fun places stands sees => (level_of_comes (s := s.with places) depth less stands shares (hx.seen sees) fits).then (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', is, since, sort, level, rfl, typed, equal⟩ := given
    exact ⟨types', objects', is, since, level, rfl, sort, typed, equal⟩)
theorem Beside.entered {held : List (Nat × Object)} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "binders_entered (Checker, Term) -> Binders") [.object s.checker, x] state (ComesBeside world types s held state (Within world types term)) :=
  h.goes fun places stands sees => binders_entered_comes (s := s.with places) _ rfl stands (hx.seen sees) fits
theorem Ranks.later {before after : Hypotheses} {type : Term} {level : Level} (h : Ranks world before type level) (more : Later before after) : Ranks world after type level :=
  let ⟨sort, typed, equal⟩ := h; ⟨sort, typed.later more, equal.later more⟩
theorem Frame.Header.later {frame : Frame} {before after : Hypotheses} {type : Term} {indices : Nat} (h : frame.Header world before type indices) (more : Later before after) : frame.Header world after type indices :=
  ⟨let ⟨level, ranks⟩ := h.lies; ⟨level, ranks.later more⟩, h.without, let ⟨rest, entered, last, level, takes, opens, long, equal, same⟩ := h.ends; ⟨rest, entered, last, level, takes.later more, opens.later more, long, equal.later more, same⟩, h.counts⟩

set_option hygiene false in
/-- What is left of a round once the level is settled: the count of the indices is added. -/
macro "tail " L:term : tactic => `(tactic| (
  have parts7 := part_is (h7.is List.mem_cons_self)
  turning [b_reads, read_made, write_made, parts7, same7, indices, List.lookup]
  turning [part_is (hide_sees ((since6.then since7).sees there5 (by nofun)) (by nofun)), List.lookup]
  refine (entered_list_count _ (by exact hide_sees ((since6.then since7).sees gone_there (by nofun)) (by nofun)) _).mpr ?_
  turning [read_made, write_made]
  obtain ⟨since8, h8⟩ := h7.makes [.list [.int gone.length]]
  have r_there := h7.is (List.mem_cons_of_mem _ List.mem_cons_self)
  have r_low := (List.getElem?_eq_some_iff.mp r_there).1
  onward int_list_extended _ (a := r) (b := objects7.length) (by omega) (by exact h8.is (List.mem_cons_of_mem _ List.mem_cons_self)) (by exact List.getElem?_concat_length)
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨since9, h9⟩ := h8.changes_at [_] (.list (counts.map (fun (count : Nat) => .int count) ++ [.int gone.length])) (by nofun)
  obtain ⟨since10, h10⟩ := h9.changes_at [] (.record "BlockCheck" (replaced "indices" (.object r) F)) (by nofun)
  turning [read_made, write_made, State.listed, State.changed, h9.is List.mem_cons_self]
  have onto := since7.then (since8.then (since9.then since10))
  have last := since5.then (since6.then onto)
  refine ⟨⟨types6, _, (since.then (since4.then last)), rfl, rfl, rfl, by carried held_is, by carried b_is, replaced "indices" (.object r) F, counts ++ [gone.length], $L, by simpa using h10, ?_, fun name other => ?_, by simp [counted], fun place type low is => ?_⟩,
    by simp [State.read, State.write, lookup_replaced, limitOf]⟩
  · rw [lookup_replaced]; simpa using level7
  · rw [lookup_replaced]; split
    · next is => rw [is]; exact indices.symm
    · exact same7 name other
  · rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
    · obtain ⟨count, at_count, header⟩ := before place type low is
      exact ⟨count, by rw [List.getElem?_append_left (by omega)]; exact at_count, header.lies, header.without, header.ends, header.counts⟩
    · obtain rfl : block.types[place] = type := by rw [List.getElem?_eq_getElem few] at is; exact Option.some.inj is
      exact ⟨gone.length, by rw [List.getElem?_append_right (by omega)]; simp [counted], ⟨rank, ranks.later (since3.then (since4.then last)).extends⟩, without no,
        ⟨after, entered, rest, level_, takes.later last.extends, opens.later (since6.then onto).extends, gone_long.symm, computes.1, same_⟩, gone_long ▸ takes.counts opens none_ fun key _ is => by cases is ▸ computes.stays (is ▸ trivial)⟩))
macro "heads% " name:str : term => `(variable% $name ∈ "headers_checked (BlockCheck) -> ø")
/-- What the check of the first headers has written, and what it means. -/
def Headed (world : World) (s : Site) (b r : Nat) (fields : List (String × Value)) (others : List (Nat × Object)) (keys parameters : List Int) (block : WrittenBlock) (done : Nat) (types : List Term) (objects : List Object) : Prop :=
  ∃ fields' indices level, Beside world types s ((b, .record "BlockCheck" fields') :: (r, .list (indices.map fun (count : Nat) => .int count)) :: others) objects ∧ fields'.lookup "level" = some (Level.held level) ∧ (∀ name, name ≠ "level" → fields'.lookup name = fields.lookup name) ∧
    indices.length = done ∧ ∀ (place : Nat) type, place < done → block.types[place]? = some type → ∃ count, indices[place]? = some count ∧ (Frame.mk keys indices parameters level).Header world (typedBy types) type.type count
/-- What stands in the loop. -/
def Heading (world : World) (types : List Term) (s : Site) (b r : Nat) (fields : List (String × Value)) (others : List (Nat × Object)) (keys parameters : List Int) (block : WrittenBlock) (list : Nat) (state : State) (done : Nat) (now : State) : Prop :=
  ∃ types' objects', Since world types (s.with (b :: r :: others.map Prod.fst)) state.objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (heads% "held·") = some (.object list) ∧ now.read (heads% "b") = some (.object b) ∧ Headed world s b r fields others keys parameters block done types' objects'
theorem headers_checked_goes (depth : Nat) (less : Below world depth) {keys parameters : List Int} {b r : Nat} {fields : List (String × Value)} {others : List (Nat × Object)} {held : List (Nat × Object)} {block : WrittenBlock} {w : Value} {state : State}
    (by_ : held = (b, .record "BlockCheck" fields) :: (r, .list []) :: others) (h : Beside world types s held state.objects) (shares : state.globals = s.shared)
    (enters : Enters s keys parameters ((s.by held).seen state.objects) fields) (level : fields.lookup "level" = some Level.zero.held) (indices : fields.lookup "indices" = some (.object r))
    (block_is : fields.lookup "block" = some w) (writes : Writes ((s.by held).seen state.objects) block w) (known : ∀ key ∈ parameters, ∃ type, typedBy types key = some type) (fits : ∀ type ∈ block.types, Fit world types 0 type.type) :
    Calls (checking depth) (key% "headers_checked (BlockCheck) -> ø") [.object b] state (Right fun _ after => ∃ types' objects', after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧
      Headed world s b r fields others keys parameters block block.types.length types' objects') := by
  have walks (value : Value) : Gives exported (key% "walked (list<BlockType>) -> list<BlockType>") [value] value := by word_does []
  obtain ⟨written, levels, list_, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  subst by_
  have at_ : (b, .record "BlockCheck" fields) ∈ (b, .record "BlockCheck" fields) :: (r, .list []) :: others := by simp
  obtain ⟨headline, heads⟩ : ∃ t, Gives exported (key% "ENUM_HEADER () -> text") [] (.text t) := ⟨"enum header", by word_does []⟩
  refine Calls.right (function := function% "headers_checked (BlockCheck) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fun name locals => part_is (h.is at_) (State.mk locals state.globals state.objects state.world) name rfl, block_is, fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup, ↓(walks _).calls]
  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => Heading world types s b r fields others keys parameters block list state done now) _ rfl ?_
      ⟨types, _, .here h.stands, rfl, rfl, rfl, by reads, by reads, fields, [], .zero, by simpa using h, level, fun _ _ => rfl, rfl, by omega⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨types1, objects1, since1, rfl, rfl, rfl, held_is, b_is, fields', counts, level', h1, level_is, same, counted, all⟩
    turning [held_is, b_is]
    onward family_list_item _ _ (by exact hide_sees (since1.sees listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    have few : done < block.types.length := by omega
    obtain ⟨other, at_other, address, name, x, cases_, rfl, there', hx, -⟩ := each done block.types[done] (List.getElem?_eq_getElem few)
    cases item_at.symm.trans at_other
    have parts {types' : List Term} {objects : List Object} (is : Beside world types' s ((b, .record "BlockCheck" fields') :: (r, .list (counts.map fun (count : Nat) => .int count)) :: others) objects) := part_is (is.is (List.mem_cons_self))
    have enters' : Enters s keys parameters _ fields' :=
      have seen := Enters.seen (Since.sees since1) enters
      ⟨(same _ (by simp)).trans seen.checker, by rw [same _ (by simp)]; exact seen.parameters, by rw [same _ (by simp)]; exact seen.types⟩
    obtain ⟨q, types_is, types_⟩ := enters'.types
    have b_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (heads% "b") = some (.object b) := fun _ => b_is
    have hx := hx.seen since1.sees
    have fits1 := since1.fits (fits _ (List.getElem_mem few))
    have typed {objects : List Object} (sees : Sees ((s.with (b :: r :: others.map Prod.fst)).seen state.objects) objects) := part_is (sees there' (by nofun))
    turning [held_is, b_is, parts h1, enters'.checker, typed (Sees.then (Since.sees since1) hide_sees), List.lookup]
    onward Beside.ranked (depth := depth) (state := State.mk _ _ _ _) (by exact h1) (less.under (by omega)) (by exact shares) (by exact hx) (by exact fits1)
    rintro _ _ ⟨types2, objects2, rfl, since2, h2, rank, rfl, ranks⟩
    turning [b_reads, read_made, write_made, parts h2, typed (Sees.then (Since.sees (since1.then since2)) hide_sees), types_is, List.lookup]
    onward holds_is depth (State.mk _ _ _ _) (by exact (hx.seen since2.sees).seen hide_sees) (by exact (types_.seen since2.sees).seen hide_sees)
    rintro _ _ ⟨yes, more, rfl, rfl, without⟩
    obtain ⟨since3, h3⟩ := h2.makes more
    turning [read_made, write_made]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun no => ?_⟩
    turning [b_reads, read_made, write_made, parts h3, enters'.checker, typed (Sees.then (Since.sees (since1.then (since2.then since3))) hide_sees), List.lookup, ↓heads.calls]
    have since := since1.then (since2.then since3)
    onward parameters_passed_goes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h3) (List.mem_cons_self) (by exact shares) (by exact enters'.seen (since2.then since3).sees) (fun key among => let ⟨type, is⟩ := known key among; ⟨type, since.extends is⟩)
      (by exact hx.seen (since2.then since3).sees) (by exact (since2.then since3).fits fits1)
    rintro inner _ ⟨types4, objects4, rfl, since4, h4, after, h_after, fits4, takes⟩
    turning [b_reads, read_made, write_made]
    onward Beside.entered (state := State.mk _ _ _ _) (by exact h4) (by exact h_after) (by exact fits4)
    rintro _ _ ⟨types5, objects5, rfl, since5, h5, entered, rest, address', list', y, rfl, there5, hy, fits5, opens, none_, gone, gone_there, gone_long, -⟩
    turning [b_reads, read_made, write_made, parts h5, enters'.checker, part_is (hide_sees there5 (by nofun)), List.lookup]
    onward Beside.computed (state := State.mk _ _ _ _) (by exact h5) (less depth (by omega)) (by exact shares) (by exact hy) (by exact fits5)
    rintro v _ ⟨types6, objects6, rfl, since6, h6, result, hv, computes⟩
    obtain ⟨shape, shaped, reads, -⟩ := held_reads hv
    have reads := fun locals => reads (State.mk locals state.globals objects6 state.world) hide_sees
    cases result with
    | sort level_ =>
      simp only [Shaped] at shaped; subst shaped
      turning [reads, read_made, write_made]
      turning [b_reads, read_made, write_made, parts h6, List.lookup, same "indices" (by simp), indices]
      refine (empty_is _ (by exact h6.is (List.mem_cons_of_mem _ List.mem_cons_self)) _).mpr ?_
      turning []
      refine ⟨fun zero => ?_, fun more_ => ?_⟩
      · obtain ⟨since7, h7⟩ := h6.changes_at [] (.record "BlockCheck" (replaced "level" level_.held fields')) (by nofun)
        turning [b_reads, read_made, write_made, State.changed, h6.is List.mem_cons_self]
        have none : done = 0 := by rw [← counted]; simpa using zero
        obtain ⟨F, F_is⟩ : ∃ F, replaced "level" level_.held fields' = F := ⟨_, rfl⟩
        obtain ⟨objects7, objects7_is⟩ : ∃ objects7, objects6.set b (Object.record "BlockCheck" F) = objects7 := ⟨_, rfl⟩
        have same_ : level_.Same level_ := fun _ => rfl
        have level7 : F.lookup "level" = some level_.held := by rw [← F_is, lookup_replaced]; simp
        have same7 : ∀ name, name ≠ "level" → F.lookup name = fields.lookup name := fun name other => by rw [← F_is, lookup_replaced, ite_eq_right other]; exact same name other
        have before : ∀ (place : Nat) type, place < done → block.types[place]? = some type → ∃ count, counts[place]? = some count ∧ (Frame.mk keys counts parameters level_).Header world (typedBy types6) type.type count := by omega
        rw [F_is, objects7_is] at since7 h7
        simp only [F_is, objects7_is]
        have h7 : Beside world types6 s ((b, .record "BlockCheck" F) :: (r, .list (counts.map fun (count : Nat) => .int count)) :: others) objects7 := h7
        tail level_
      · turning [b_reads, read_made, write_made, parts h6, List.lookup, level_is]
        onward levels_equal_is depth level_ level' (State.mk _ _ _ _)
        rintro _ _ ⟨yes, more7, rfl, rfl, means⟩
        obtain ⟨since7, h7⟩ := h6.makes more7
        turning [↓(inverted _).calls]
        refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun yes => ?_⟩
        have same_ := means (by simpa using yes)
        obtain ⟨objects7, objects7_is⟩ : ∃ objects7, objects6 ++ more7 = objects7 := ⟨_, rfl⟩
        have before : ∀ (place : Nat) type, place < done → block.types[place]? = some type → ∃ count, counts[place]? = some count ∧ (Frame.mk keys counts parameters level').Header world (typedBy types6) type.type count := fun place type low is =>
          let ⟨count, at_, header⟩ := all place type low is; ⟨count, at_, header.later ((since2.then since3).then (since4.then (since5.then since6))).extends⟩
        rw [objects7_is] at since7 h7
        simp only [objects7_is]
        turning [read_made, write_made]
        have F_is := rfl (a := fields')
        have level7 := level_is
        have same7 := same
        obtain ⟨F, F_is⟩ : ∃ F, fields' = F := ⟨_, rfl⟩
        rw [F_is] at level7 same7 h7
        tail level'
    | _ =>
      first
        | (simp only [Shaped] at shaped; subst shaped)
        | obtain ⟨_, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
      turning [reads]
      exact ⟨refused_never (by rfl), by easily⟩
  · rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, since1, rfl, rfl, rfl, held_is, b_is, headed⟩
    turning []
    exact ⟨types1, since1, by rwa [long] at headed⟩
rests_on headers_checked_goes
end Language.Kernel
