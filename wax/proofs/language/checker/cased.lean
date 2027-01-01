/- Checks 2 to 4 of a block, a case of one of its types: the kernel's `case_checked`. -/
import mapped
import zero
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types types' : List Term} {s : Site}

list_extended bool_list "bool"

/-- What a case's check gives. -/
def FindsCase (objects : List Object) (found : CaseFound) (value : Value) : Prop := ∃ address list, value = .object address ∧
  objects[address]? = some (.record "CaseFacts" [("fields", .int found.fields), ("recursive", .object list), ("small", .truth found.determined)]) ∧ objects[list]? = some (.list (found.recursive.map fun (place : Nat) => .int place))
theorem FindsCase.seen {objects others : List Object} {found : CaseFound} {value : Value} (sees : Sees objects others) (h : FindsCase objects found value) : FindsCase others found value := by
  obtain ⟨address, list, rfl, there, listed⟩ := h; exact ⟨address, list, rfl, sees there (by nofun), sees listed (by nofun)⟩
theorem case_facts_made (count list tells : Value) (state : State) (post : Post) : Calls exported (key% "CaseFacts (int, list<int>, bool) -> CaseFacts") [count, list, tells] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "CaseFacts" [("fields", count), ("recursive", list), ("small", tells)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- What is known of a field once it is checked: its level, whether that is Prop, and whether the field holds a type of the block. -/
def FieldRight (frame : Frame) (world : World) (hypotheses : Hypotheses) (field : Term) (proof holds : Bool) : Prop :=
  ∃ level, Ranks world hypotheses field level ∧ proof = level.isZero ∧ (frame.level.Same .zero ∨ level.AtMost frame.level) ∧ frame.Positive world hypotheses field holds
theorem FieldRight.later {frame : Frame} {before after : Hypotheses} {field : Term} {proof holds : Bool} (h : FieldRight frame world before field proof holds) (more : Later before after) : FieldRight frame world after field proof holds :=
  let ⟨level, ranks, is, low, positive⟩ := h; ⟨level, ranks.later more, is, low, positive.later more⟩
macro "cased% " name:str : term => `(variable% $name ∈ "case_checked (BlockCheck, WrittenCase, int) -> CaseFacts")
/-- What is known of the first fields. -/
def FieldsRight (frame : Frame) (world : World) (hypotheses : Hypotheses) (entered : List (Int × Term)) (done : Nat) (proofs : List Bool) (places : List Nat) : Prop :=
  proofs.length = done ∧ (∀ place ∈ places, place ≤ done) ∧ ∀ (at_ : Nat) one, at_ < done → entered[at_]? = some one → ∃ proof, proofs[at_]? = some proof ∧ FieldRight frame world hypotheses one.2 proof (decide (at_ + 1 ∈ places))
theorem FieldsRight.next {frame : Frame} {before after : Hypotheses} {entered : List (Int × Term)} {done : Nat} {proofs : List Bool} {places : List Nat} {one : Int × Term} {proof holds : Bool} (h : FieldsRight frame world before entered done proofs places) (more : Later before after)
    (is : entered[done]? = some one) (field : FieldRight frame world after one.2 proof holds) : FieldsRight frame world after entered (done + 1) (proofs ++ [proof]) (if holds then places ++ [done + 1] else places) := by
  obtain ⟨long, low, each⟩ := h
  refine ⟨by simp [long], fun place among => ?_, fun at_ other within at_is => ?_⟩
  · split at among
    · rcases List.mem_append.mp among with old | new
      · have := low _ old; omega
      · simp at new; omega
    · have := low _ among; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp within with within | rfl
    · obtain ⟨proof', at_proof, field'⟩ := each at_ other within at_is
      refine ⟨proof', by rw [List.getElem?_append_left (by omega)]; exact at_proof, ?_⟩
      have : (at_ + 1 ∈ if holds then places ++ [done + 1] else places) ↔ at_ + 1 ∈ places := by split <;> simp; omega
      simpa only [this] using field'.later more
    · obtain rfl : one = other := Option.some.inj (is.symm.trans at_is)
      refine ⟨proof, by rw [← long]; simp, ?_⟩
      have : decide (at_ + 1 ∈ if holds then places ++ [at_ + 1] else places) = holds := by
        cases holds with
        | true => simp
        | false => simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; exact fun among => by have := low _ among; omega
      rw [this]; exact field
set_option hygiene false in
/-- The end of a round: whether the field is a proof is added. -/
macro "proof_added " since:term:max h:term:max : tactic => `(tactic| (
  have since9 := $since
  have h9 := $h
  turning [↓(is_zero_is _).calls, p_reads, read_made, write_made]
  obtain ⟨since10, h10⟩ := h9.makes [.list [.truth level.isZero]]
  have p_there := h10.is (List.mem_cons_of_mem _ List.mem_cons_self)
  have p_low := (List.getElem?_eq_some_iff.mp (h9.is (List.mem_cons_of_mem _ List.mem_cons_self))).1
  onward bool_list_extended (State.mk _ _ _ _) (a := p) (Nat.ne_of_lt p_low) (by exact p_there) (by exact List.getElem?_concat_length)
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨since11, h11⟩ := h10.changes_at [_] (.list (proofs.map Value.truth ++ [.truth level.isZero])) (by nofun)
  turning [read_made, write_made, State.listed, h10.is List.mem_cons_self]
  have last := since9.then (since10.then since11)
  have onto := since6.then (since7.then (since8.then last))
  exact ⟨⟨types8, _, _, _, since5.then onto, rfl, rfl, rfl, by carried b_is, by carried case_is, by carried of_is, by carried fields_is, by carried proofs_is, by carried recursive_is, by carried first_is,
    by simpa [← again] using h11, all.next onto.extends item_is ⟨level, ranks.later (since7.then (since8.then last)).extends, rfl, allowed, positive.later last.extends⟩⟩, by carried (rfl : some _ = some _)⟩))
set_option hygiene false in
/-- What is left of a round once the field's level is allowed. -/
macro "field_placed " since:term:max h:term:max : tactic => `(tactic| (
  have since7 := $since
  have h7 := $h
  have sees7 : Sees _ _ := Sees.then sees5 (Since.sees (since6.then since7))
  turning [b_reads, c_reads, read_made, write_made, part_is (hide_sees (sees7 (Since.sees since there (by nofun)) (by nofun)) (by nofun)), List.lookup]
  onward positive_goes depth (less.under (by omega)) (name := name) (state := State.mk _ _ _ _) (by exact h7) (List.mem_append_right [_, _] at_) (by exact shares) (by exact (checks.seen since.sees).seen sees7) (by exact hd.seen sees7) (by exact (since6.then since7).fits fits5)
  rintro _ _ ⟨types8, objects8, rfl, since8, h8, holds, rfl, positive⟩
  have again : 1 + ((done : Int) + 1) - 1 = ((done + 1 : Nat) : Int) := by omega
  cases holds with
  | false =>
    turning []
    proof_added (Since.here h8.stands) h8
  | true =>
    turning [r_reads, read_made, write_made]
    obtain ⟨sinceA, hA⟩ := h8.makes [.list [.int (1 + ((done : Int) + 1) - 1)]]
    have r_there := hA.is List.mem_cons_self
    have r_low := (List.getElem?_eq_some_iff.mp (h8.is List.mem_cons_self)).1
    onward int_list_extended (State.mk _ _ _ _) (a := r) (Nat.ne_of_lt r_low) (by exact r_there) (by exact List.getElem?_concat_length)
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨sinceB, hB⟩ := hA.changes_at [] (.list (places.map (fun (place : Nat) => Value.int place) ++ [.int (1 + ((done : Int) + 1) - 1)])) (by nofun)
    turning [State.listed]
    have sinceC := sinceA.then sinceB
    generalize (objects8 ++ [Object.list [Value.int (1 + ((done : Int) + 1) - 1)]]).set r _ = objects9 at sinceC hB ⊢
    proof_added sinceC hB))
theorem Term.arguments_applied {values : List Term} : ∀ {function : Term}, (function.applied values).arguments = function.arguments ++ values := by
  induction values with
  | nil => simp [Term.applied]
  | cons value values ih => intro function; show ((Term.apply function value).applied values).arguments = _; rw [ih]; simp [Term.arguments]
/-- What stands in the loop. -/
def Casing (world : World) (frame : Frame) (types : List Term) (s : Site) (held : List (Nat × Object)) (b p r a : Nat) (c : Value) (of : Nat) (entered : List (Int × Term)) (state : State) (objects : List Object) (done : Nat) (now : State) : Prop :=
  ∃ types' objects' proofs places, Since world types (s.with (r :: p :: held.map Prod.fst)) objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (cased% "b") = some (.object b) ∧ now.read (cased% "case") = some c ∧ now.read (cased% "of") = some (.int (of + 1)) ∧ now.read (cased% "fields") = some (.object a) ∧ now.read (cased% "proofs") = some (.object p) ∧ now.read (cased% "recursive") = some (.object r) ∧
    now.read (cased% "first·") = some (.int 1) ∧ Beside world types' s ((r, .list (places.map fun (place : Nat) => .int place)) :: (p, .list (proofs.map .truth)) :: held) objects' ∧ FieldsRight frame world (typedBy types') entered done proofs places
theorem case_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b : Nat} {fields : List (String × Value)} {held : List (Nat × Object)} {block : WrittenBlock} {of : Nat} {case : Term} {c w : Value} {state : State}
    (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared) (checks : Checks s frame ((s.by held).seen state.objects) fields)
    (block_is : fields.lookup "block" = some w) (written : Writes ((s.by held).seen state.objects) block w)
    (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (writes : WritesCase ((s.by held).seen state.objects) case c) (fits : Fit world types 0 case) :
    Calls (checking depth) (key% "case_checked (BlockCheck, WrittenCase, int) -> CaseFacts") [.object b, c, .int (of + 1)] state
      (ComesBeside world types s held state fun types' objects value => ∃ found, FindsCase objects found value ∧ frame.Case world (typedBy types') of case found) := by
  have parts {types' : List Term} {more : List (Nat × Object)} {objects : List Object} (is : Beside world types' s (more ++ held) objects) := fun name locals => part_is (is.is (List.mem_append_right more at_)) (State.mk locals state.globals objects state.world) name rfl
  have parts' {types' : List Term} {more : List (Nat × Object)} {objects : List Object} (is : Beside world types' s (more ++ held) objects) := part_is (is.is (List.mem_append_right more at_))
  obtain ⟨c_at, name, x, rfl, there, hx⟩ := writes
  obtain ⟨ruled, rule⟩ : ∃ t, Gives exported (key% "CASE_TYPE () -> text") [] (.text t) := ⟨"case type", by word_does []⟩
  have case_part {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := fun name locals => part_is (sees there (by nofun)) (State.mk locals state.globals objects state.world) name rfl
  refine Calls.right (function := function% "case_checked (BlockCheck, WrittenCase, int) -> CaseFacts") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [parts (more := []) h, checks.checker, case_part hide_sees, List.lookup]
  onward Beside.ranked (depth := depth) (state := State.mk _ _ _ _) (by exact h) (less.under (by omega)) (by exact shares) (by exact hx) fits
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, rank, rfl, ranks⟩
  straight [parts (more := []) h1, checks.checker, case_part (Sees.then (Since.sees since1) hide_sees), List.lookup, ↓rule.calls]
  onward parameters_passed_goes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h1) at_ (by exact shares) (by exact checks.toEnters.seen since1.sees) (fun key among => let ⟨type, is⟩ := known key among; ⟨type, since1.extends is⟩)
    (by exact hx.seen since1.sees) (by exact since1.fits fits)
  rintro inner _ ⟨types2, objects2, rfl, since2, h2, after, h_after, fits2, takes⟩
  straight []
  onward Beside.entered (state := State.mk _ _ _ _) (by exact h2) (by exact h_after) (by exact fits2)
  rintro _ _ ⟨types3, objects3, rfl, since3, h3, entered, rest, a, list, y, rfl, there3, hy, fits3, opens, none_, gone, gone_there, gone_long, gone_each, gone_apart, gone_new⟩
  have since := since1.then (since2.then since3)
  straight []
  have h4 := (h3.more [.list []] (place := objects3.length) (object := .list []) (Nat.le_refl _) (by simp) (by nofun)).more [.list []] (place := objects3.length + 1) (object := .list []) (by simp) (by simp) (by nofun)
  have sees4 : Sees ((s.by held).seen objects3) ((s.with ([objects3.length + 1, objects3.length] ++ held.map Prod.fst)).seen (objects3 ++ ([.list []] ++ [.list []]))) := Site.with_more (by simp) _
  rw [← List.append_assoc] at sees4
  have beyond {types' : List Term} {objects : List Object} (next : Since world types3 (s.with ([objects3.length + 1, objects3.length] ++ held.map Prod.fst)) (objects3 ++ [.list []] ++ [.list []]) types' objects) : Since world types (s.by held) state.objects types' objects := since.beyond (news := [objects3.length + 1, objects3.length]) (more := [.list []] ++ [.list []]) (by simp) (by rw [← List.append_assoc]; exact next)
  generalize objects3.length = p at h4 sees4 beyond ⊢
  generalize p + 1 = r at h4 sees4 beyond ⊢
  generalize objects3 ++ [Object.list []] ++ [Object.list []] = objects4 at h4 sees4 beyond ⊢
  straight [fun name locals => part_is (hide_sees (sees4 there3 (by nofun)) (by nofun)) (State.mk locals state.globals objects4 state.world) name rfl, List.lookup]
  refine (entered_list_count _ (by exact hide_sees (sees4 gone_there (by nofun)) (by nofun)) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (Casing world frame types3 s held b p r a (.object c_at) of entered state objects4) entered.length (by omega) ?_
      ⟨types3, _, [], [], .here h4.stands, rfl, rfl, rfl, by reads, by reads, by reads, by reads, by reads, by reads, by reads, h4, rfl, by simp, by omega⟩ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨types5, objects5, proofs, places, since5, rfl, rfl, rfl, b_is, case_is, of_is, fields_is, proofs_is, recursive_is, first_is, h5, all⟩
    have sees5 : Sees _ _ := Sees.then sees4 since5.sees
    turning [fields_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls, part_is (hide_sees (sees5 there3 (by nofun)) (by nofun)), List.lookup]
    onward entered_list_item _ _ (by exact hide_sees (sees5 gone_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega] at item_at
    have item_is := List.getElem?_eq_getElem within
    generalize entered[done] = one at item_is
    obtain ⟨other, at_other, address, dx, v, w', body, rfl, item_there, hd, -⟩ := gone_each done one item_is
    cases item_at.symm.trans at_other
    have fits5 := since5.fits (gone_new one (List.mem_of_getElem? item_is)).2.2
    have b_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "b") = some (.object b) := fun _ => b_is
    have p_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "proofs") = some (.object p) := fun _ => proofs_is
    have r_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "recursive") = some (.object r) := fun _ => recursive_is
    have c_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "case") = some (.object c_at) := fun _ => case_is
    turning [part_is (hide_sees (sees5 item_there (by nofun)) (by nofun)), List.lookup, b_reads, read_made, write_made, parts' (more := [_, _]) h5, checks.checker]
    onward Beside.ranked (depth := depth) (state := State.mk _ _ _ _) (by exact h5) (less.under (by omega)) (by exact shares) (by exact hd.seen sees5) (by exact fits5)
    rintro _ _ ⟨types6, objects6, rfl, since6, h6, level, rfl, ranks⟩
    turning [b_reads, read_made, write_made, parts' (more := [_, _]) h6, checks.level]
    turning [↓(is_zero_is _).calls, ↓(inverted _).calls]
    refine ⟨fun not_zero => ?_, fun is_zero => ?_⟩
    · turning [b_reads, read_made, write_made, parts' (more := [_, _]) h6, checks.level]
      onward level_at_most_is depth level frame.level (State.mk _ _ _ _)
      rintro _ _ ⟨yes, more, rfl, rfl, low⟩
      obtain ⟨since7, h7⟩ := h6.makes more
      turning [↓(inverted _).calls]
      refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun yes => ?_⟩
      have allowed : frame.level.Same .zero ∨ level.AtMost frame.level := .inr (low (by simpa using yes))
      field_placed since7 h7
    · have allowed : frame.level.Same .zero ∨ level.AtMost frame.level := .inl ((Level.zero_is _).mp (by simpa using is_zero))
      field_placed (Since.here h6.stands) h6
  · rintro ⟨locals, _, _, _⟩ ⟨types5, objects5, proofs, places, since5, rfl, rfl, rfl, b_is, case_is, of_is, fields_is, proofs_is, recursive_is, -, h5, all⟩
    have sees5 : Sees _ _ := Sees.then sees4 since5.sees
    have b_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "b") = some (.object b) := fun _ => b_is
    have c_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "case") = some (.object c_at) := fun _ => case_is
    have of_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "of") = some (.int (of + 1)) := fun _ => of_is
    have p_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "proofs") = some (.object p) := fun _ => proofs_is
    have r_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "recursive") = some (.object r) := fun _ => recursive_is
    have a_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (cased% "fields") = some (.object a) := fun _ => fields_is
    turning [b_reads, a_reads, parts' (more := [_, _]) h5, checks.checker, part_is (hide_sees (sees5 there3 (by nofun)) (by nofun)), List.lookup]
    onward Beside.computed (state := State.mk _ _ _ _) (by exact h5) (less depth (by omega)) (by exact shares) (by exact hy.seen sees5) (by exact since5.fits fits3)
    rintro v _ ⟨types6, objects6, rfl, since6, h6, result, hv, computes⟩
    have sees6 : Sees _ objects6 := Sees.then (Sees.then sees5 (Since.sees since6)) hide_sees
    have sees0 : Sees ((s.by held).seen state.objects) objects6 := Sees.then (Since.sees since) sees6
    have hv := hv.seen hide_sees
    have checks := checks.seen sees0
    have there := sees0 there (by nofun)
    have there3 := sees6 there3 (by nofun)
    have gone_there := sees6 gone_there (by nofun)
    have b_part (more : List Object) := part_is (kept more (h6.is (List.mem_append_right [_, _] at_)))
    turning [b_reads, c_reads, read_made, write_made, part_is there, List.lookup]
    onward occurrence_is depth (State.mk _ _ _ _) (by exact h6.is (List.mem_append_right [_, _] at_)) (by exact checks) (by exact hv)
    rintro _ _ ⟨m7, rfl, found⟩
    turning [of_reads, read_made, write_made]
    have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
    rcases found with rfl | ⟨place, own, rfl, names_⟩
    · turning [↓(differs _ _).calls]
      exact ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun same => by omega⟩
    turning [↓(differs _ _).calls]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun same => ?_⟩
    obtain rfl : place = of := by omega
    turning [read_made, write_made]
    onward arguments_is (seen := objects6) result v (State.mk _ _ _ _) (by exact Sees.more m7) (by exact hv)
    rintro given _ ⟨items, ⟨m9, given_at, rfl, rfl, -, listed⟩, long, each⟩
    obtain ⟨m, m_is⟩ : ∃ m, m7 ++ m9 = m := ⟨_, rfl⟩
    simp only [List.append_assoc, m_is] at listed ⊢
    have whole : AllHeld (objects6 ++ m) result.arguments (.object given_at) := ⟨given_at, items, rfl, listed, long, fun at_ term is => let ⟨item, at_item, held_⟩ := each at_ term is; ⟨item, at_item, held_.later m⟩⟩
    obtain ⟨u, parameters_is, parameters⟩ := checks.parameters
    turning [b_reads, b_part, read_made, write_made, parameters_is]
    refine ((parameters.seen (Sees.more m)).held.counts _ (by exact fun there _ => there) _).mpr ?_
    turning []
    have parts_of : result.arguments = frame.parameters.map .free ++ own := by obtain ⟨key, -, is⟩ := names_.is; rw [is, Term.arguments_applied]; rfl
    refine Calls.new (state := State.mk _ _ _ _) (dropped_is (list := .object given_at) frame.parameters.length (by exact whole) (by simp [parts_of])) ?_
    rintro _ m10 ⟨dropped, own_items, rfl, own_there, own_long, own_each⟩
    rw [parts_of, List.drop_left' (by simp)] at own_long own_each
    obtain ⟨n, n_is⟩ : ∃ n, m ++ m10 = n := ⟨_, rfl⟩
    simp only [List.append_assoc, n_is] at own_there own_each ⊢
    turning [a_reads, read_made, write_made, part_is (kept n there3), List.lookup]
    refine (entered_list_count _ (by exact kept n gone_there) _).mpr ?_
    turning []
    refine (ranged _ _ _ _).mpr ?_
    turning []
    refine Calls.new (state := State.mk _ _ _ _) (range_list 1 gone.length gone.length (by omega) _ (objects6.length + n.length) (by rw [← List.length_append]; exact List.getElem?_concat_length)) ?_
    rintro _ m11 ⟨ones, rfl, placed⟩
    obtain ⟨n', n'_is⟩ : ∃ n', n ++ ([.record "Range" [("from", .int 1), ("last", .int gone.length)]] ++ m11) = n' := ⟨_, rfl⟩
    have own_there : (objects6 ++ n')[dropped]? = some (Object.list own_items) := by rw [← n'_is, ← List.append_assoc]; exact kept _ own_there
    have own_each := fun place term is => let ⟨item, at_item, held_⟩ := own_each place term is; (⟨item, at_item, by rw [← n'_is, ← List.append_assoc]; exact held_.later _⟩ : ∃ item, own_items[place]? = some item ∧ Held (objects6 ++ n') term item)
    simp only [List.append_assoc, n'_is] at placed ⊢
    have p_there := h6.is (List.mem_cons_of_mem _ List.mem_cons_self)
    turning [p_reads, a_reads, read_made, write_made]
    have each_field : ∀ less, less < depth → ∀ (done : Nat) item (now : State), (ints 1 gone.length)[done]? = some item →
        (∃ more, now.objects = objects6 ++ n' ++ more ∧ ∀ at_ < done, ∀ one, entered[at_]? = some one → proofs[at_]? = some true ∨ .free one.1 ∈ own) → now.globals = state.globals → now.world = state.world →
        Calls (checking less) (key% "λ (fn λ<list<bool>, list<Term>, Binders>, int) -> bool" ∈ "case_checked (BlockCheck, WrittenCase, int) -> CaseFacts") [item] now
          (Right (Tested (fun done objects => ∃ more, objects = objects6 ++ n' ++ more ∧ ∀ at_ < done, ∀ one, entered[at_]? = some one → proofs[at_]? = some true ∨ .free one.1 ∈ own) done now))
          [(cased% "proofs", .object p), (cased% "indices", .object dropped), (cased% "fields", .object a)] := by
      rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more, rfl, before⟩ rfl rfl
      obtain ⟨low, rfl⟩ : done < gone.length ∧ item = .int (done + 1) := by
        obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
        simp only [ints, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at inside is
        exact ⟨inside, by rw [← is, Int.add_comm]⟩
      simp only [List.append_assoc]
      simp only [↓calls_stay]; refine Calls.plainly (function := _) (by known) (by rfl) ?_
      straight []
      onward bool_list_item _ _ (by exact kept (n' ++ more) p_there)
      rintro proof _ ⟨rfl, -, proof_at⟩
      have proof_at := proof_at (by omega)
      rw [show ((done : Int) + 1 - 1).toNat = done by omega] at proof_at
      obtain ⟨proof, at_proof, rfl⟩ : ∃ proof, proofs[done]? = some proof ∧ Value.truth proof = _ := by simpa using proof_at
      have step (fits : ∀ one, entered[done]? = some one → proofs[done]? = some true ∨ .free one.1 ∈ own) (place : Nat) (less : place < done + 1) (one : Int × Term) (is : entered[place]? = some one) : proofs[place]? = some true ∨ .free one.1 ∈ own :=
        (Nat.lt_succ_iff_lt_or_eq.mp less).elim (fun less => before place less one is) (fun same => by subst same; exact fits one is)
      cases proof with
      | true =>
        straight []
        exact ⟨true, _, rfl, rfl, ⟨more, rfl⟩, fun place less key type is => step (fun _ _ => .inl at_proof) place less (key, type) is⟩
      | false =>
        straight []
        have item_is := List.getElem?_eq_getElem (gone_long ▸ low)
        generalize entered[done]'(gone_long ▸ low) = one at item_is
        obtain ⟨other, at_other, address, dx, v', w', body, rfl, item_there, -, varies, -⟩ := gone_each done one item_is
        have item_there := sees6 item_there (by nofun)
        have varies := varies.seen sees6
        onward term_list_any (means := .free one.1 ∈ own) (state := State.mk _ _ _ _) (items := own_items) (by rw [← List.append_assoc]; exact kept _ own_there) (by
          rintro item among more' locals
          obtain ⟨at_', low', rfl⟩ := List.mem_iff_getElem.mp among
          obtain ⟨item, is, held_⟩ := own_each at_' _ (List.getElem?_eq_getElem (own_long ▸ low'))
          cases (List.getElem?_eq_getElem low').symm.trans is
          refine Calls.plainly (function := _) (by known) (by rfl) ?_
          have kept_ {address : Nat} {object : Object} (there : objects6[address]? = some object) : (objects6 ++ (n' ++ more) ++ more')[address]? = some object := kept _ (kept _ there)
          straight [fun name locals => part_is (kept_ there3) (State.mk locals state.globals (objects6 ++ (n' ++ more) ++ more') state.world) name rfl, List.lookup]
          onward entered_list_item _ _ (by exact kept_ gone_there)
          rintro item' _ ⟨rfl, -, item_at⟩
          have item_at := item_at (by omega)
          rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
          cases item_at.symm.trans at_other
          straight [fun name locals => part_is (kept_ item_there) (State.mk locals state.globals (objects6 ++ (n' ++ more) ++ more') state.world) name rfl, List.lookup]
          refine Calls.new (state := State.mk _ _ _ _) (same_is _ (.free one.1) _ _ _ (by simpa using held_.later (more ++ more')) (by exact varies.held.seen (fun there _ => kept_ there))) ?_
          rintro _ more'' ⟨yes, rfl, is, -⟩
          exact ⟨yes, more'', rfl, rfl, fun yes_is => is yes_is ▸ List.getElem_mem (own_long ▸ low')⟩)
        rintro _ _ ⟨yes, more', rfl, rfl, is⟩
        straight []
        refine ⟨yes, _, rfl, rfl, ⟨more ++ more', by simp⟩, fun place less key type is' => ?_⟩
        cases yes with
        | true => exact step (fun one' is' => by cases item_is.symm.trans is'; exact .inr (is rfl)) place less (key, type) is'
        | false => exact before place less (key, type) is'
    onward all_ints (state := State.mk _ _ _ _) (items := ints 1 gone.length)
      (kept := fun done objects => ∃ more, objects = objects6 ++ n' ++ more ∧ ∀ at_ < done, ∀ one, entered[at_]? = some one → proofs[at_]? = some true ∨ .free one.1 ∈ own)
      (fun _ _ ⟨more, is, _⟩ => is ▸ kept _ placed) (fun less low done item now at_ is globals_ world_ => each_field less low done item now at_ is globals_ world_) ⟨[], by simp, by omega⟩
    rintro _ _ ⟨yes, done, objects, rfl, rfl, ⟨m12, rfl, determined⟩, done_all⟩
    turning [a_reads, r_reads, read_made, write_made, part_is (kept m12 (kept n' there3)), List.lookup]
    refine (entered_list_count _ (by exact kept m12 (kept n' gone_there)) _).mpr ?_
    turning [r_reads, read_made, write_made]
    refine (case_facts_made _ _ _ _ _).mpr ?_
    turning []
    obtain ⟨k, k_is⟩ : ∃ k, n' ++ (m12 ++ [Object.record "CaseFacts" [("fields", .int gone.length), ("recursive", .object r), ("small", .truth yes)]]) = k := ⟨_, rfl⟩
    obtain ⟨since7, h7⟩ := h6.makes k
    have there_ : (objects6 ++ k)[(objects6 ++ n' ++ m12).length]? = some (.record "CaseFacts" [("fields", .int entered.length), ("recursive", .object r), ("small", .truth yes)]) := by rw [← k_is, ← gone_long, ← List.append_assoc, ← List.append_assoc]; exact List.getElem?_concat_length
    have more3 : Later (typedBy types3) (typedBy types6) := (since5.then (since6.then since7)).extends
    have more2 : Later (typedBy types2) (typedBy types3) := since3.extends
    have whole_ : objects6 ++ n' ++ m12 ++ [Object.record "CaseFacts" [("fields", .int gone.length), ("recursive", .object r), ("small", .truth yes)]] = objects6 ++ k := by simp [← k_is]
    rw [whole_]
    have dropped7 : Beside world types6 s held (objects6 ++ k) := Beside.drops (news := [_, _]) h7
    refine ⟨types6, beyond (since5.then (since6.then since7)), dropped7, ⟨entered.length, places, yes⟩, ⟨(objects6 ++ n' ++ m12).length, r, by simp [Nat.add_assoc], ?_, ?_⟩,
      ⟨rank, ranks.later (since2.then since3).extends |>.later more3⟩, ⟨after, entered, rest, result, own, takes.later more2 |>.later more3, opens.later more3, ?_, rfl, (computes.1 : Becomes _ _ _ _), names_, fun place key field is => ?_⟩, takes.counts opens none_ fun key among is => ?_, fun level is => ?_⟩
    · have drop6 : Beside world types6 s held objects6 := Beside.drops (news := [_, _]) h6
      simp only [Site.seen, hide, List.getElem?_mapIdx, there_, Option.map_some, Option.some.injEq]
      exact ite_eq_right fun own_ => by have := drop6.stands.checking.inside _ (Site.own_is.mp own_); simp at this; omega
    · exact Beside.outside (news := [_, _]) h7 List.mem_cons_self
    · refine List.nodup_append.mpr ⟨apart, gone_apart, fun key among other among' same => ?_⟩
      subst same
      obtain ⟨one, at_one, rfl⟩ := List.mem_map.mp among'
      obtain ⟨type, typed⟩ := known _ among
      have := (since1.then since2).extends typed
      rw [(gone_new one at_one).1] at this; cases this
    · obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp is
      obtain ⟨proof, at_proof, level, ranks', proof_is, low, positive⟩ := all.2.2 place (key, field) inside is
      have more6 : Later (typedBy types5) (typedBy types6) := (since6.then since7).extends
      refine ⟨level, ranks'.later more6, low, positive.later more6, fun yes_is => ?_⟩
      have done_is := done_all yes_is
      simp only [ints, List.length_map, List.length_range] at done_is
      rcases determined place (by omega) (key, field) is with proof' | among
      · rw [at_proof] at proof'; cases proof'; exact .inl ((Level.zero_is _).mp proof_is.symm)
      · exact .inr among
    · obtain ⟨own_, -, made⟩ := names_.is
      have := congrArg Term.arguments (made.symm.trans ((computes.stays (is ▸ trivial)).trans is))
      rw [Term.arguments_applied] at this
      simp [Term.arguments] at this
      rw [this.1] at among; cases among
    · obtain rfl := opens.of_sort (takes.of_sort is)
      obtain ⟨key, -, made⟩ := names_.is
      have := congrArg Term.head (made.symm.trans (computes.stays trivial))
      rw [Term.head_applied] at this; cases this
rests_on case_checked_goes
end Language.Kernel
