exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
edit('helpers.lean',[
("    refine ⟨s, .same ready, by rw [operates]; exact objects, .inl ⟨value, [v], by rw [operates]; simp [found_","    refine .inr ⟨s, .same ready, by rw [operates]; exact objects, .inl ⟨value, [v], by rw [operates]; simp [found_"),
("    refine ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr (.inl ⟨rfl, _, exception, ?_, raised, rfl⟩)⟩","    refine .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet, .inr ⟨rfl, _, exception, ?_, raised, rfl⟩⟩"),
])
edit('instructions.lean',[
("  | .LOCAL_TEE x => fun z","  | .GLOBAL_SET x => fun z held after given => ∃ value, with_global z x value = some after ∧ held = [val_to_instr value] ∧ given = []\n  | .LOCAL_TEE x => fun z"),
("  | local_set => intro taken known same; root same; exact ⟨_, by assumption, rfl, rfl⟩\n","  | local_set | global_set => intro taken known same; root same; exact ⟨_, by assumption, rfl, rfl⟩\n"),
])
t=open('calls.lean').read()
t=t.replace("Own cases holds types s","Own cases holder types constants holds s").replace("→ Own cases (holder classes lists) types s s' →","→ Own cases (holder classes lists) types constants holds s s' →").replace("| object : holds type","| object : holder type")
open('calls.lean','w').write(t)
edit('calls.lean',[
("inductive Own (cases : List (String × Shape)) (holds : Ty → Option typeidx) (types : typeidx → Option deftype) (s : Memory)","inductive Own (cases : List (String × Shape)) (holder : Ty → Option typeidx) (types : typeidx → Option deftype) (constants : List Constant) (holds : Memory → u64 → Int → Prop) (s : Memory)"),
("/-- A step the program's own code takes","""/-- A constant a module computes where it is first asked for: the global that keeps it from then on, the one that says it is there, and the
    number it is. -/
structure Constant where
  held : globaladdr
  filled : globaladdr
  value : Int
/-- A store in which a constant's word was kept. -/
def Memory.keeping (s : Memory) (c : Constant) (one two : globalinst) (word : u64) : Memory :=
  { s with GLOBALS := (s.GLOBALS.set! c.held { one with VALUE := int64 word }).set! c.filled { two with VALUE := number (.I32 1) } }

/-- A step the program's own code takes"""),
("\n\n\n/-- What the words and the texts","\n  | keep : c ∈ constants → holds s word c.value → s.GLOBALS[c.held]? = some one → s.GLOBALS[c.filled]? = some two → Own cases holder types constants holds s (s.keeping c one two word)\n\n/-- What the words and the texts"),
("  types : typeidx → Option deftype\n  functions_kept","  types : typeidx → Option deftype\n  constants : List Constant\n  functions_kept"),
("  /-- What the program does with its own disturbs","  /-- A constant said to be there is. -/\n  kept : ready s → ∀ c ∈ constants, c.held ≠ c.filled ∧ ∃ one two yes, s.GLOBALS[c.held]? = some one ∧ s.GLOBALS[c.filled]? = some two ∧ two.VALUE = number (.I32 yes) ∧\n    (yes ≠ 0 → ∃ word, one.VALUE = int64 word ∧ holds s word c.value)\n  /-- What the program does with its own disturbs"),
])
edit('records.lean',[("Own heap.cases heap.holder heap.types s s'","Own heap.cases heap.holder heap.types heap.constants heap.holds s s'")])
edit('patterns.lean',[
("/-- Where a module has what its functions share. -/","/-- A form a module computes once: the globals of its word and of whether it is there, and the number it gives. -/\nstructure Keep where\n  form : Form\n  held : globalidx\n  filled : globalidx\n  value : Int\n\n/-- Where a module has what its functions share. -/"),
("  bounds : List (String × Nat)\n","  bounds : List (String × Nat)\n  /-- The constants it computes once. -/\n  kept : List Keep\n"),
("  raise : ∀ place, places.raise = some place","  kept : ∀ keep ∈ places.kept, ∃ c ∈ heap.constants, c.value = keep.value ∧ m.GLOBALS[keep.held.toNat]? = some c.held ∧ m.GLOBALS[keep.filled.toNat]? = some c.filled\n  raise : ∀ place, places.raise = some place"),
("/-- A text's global gives it. -/","""/-- A global gives what it holds, and holds what it is given. -/
theorem global_ends {s : store} {m : moduleinst} {stack : List val} (at_address : m.GLOBALS[x.toNat]? = some address) (at_kept : s.GLOBALS[address]? = some kept)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (.GLOBAL_GET x :: rest) after outcome) : Within d (s, ⟨locals, m⟩) (pushed (kept.VALUE :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨got, found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [global_z, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.some.injEq] at found
  subst found
  rw [List.append_nil] at shape
  rw [pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h
theorem global_put {s : store} {m : moduleinst} {stack : List val} (at_address : m.GLOBALS[x.toNat]? = some address) (at_kept : s.GLOBALS[address]? = some kept)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: stack)) (.GLOBAL_SET x :: rest) after outcome) :
    Within d ({ s with GLOBALS := s.GLOBALS.set! address { kept with VALUE := v } }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, put, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [with_global, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.pure_def, Option.some.injEq] at put
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases one_value (List.singleton_inj.mp same)
  subst put
  simpa using h

/-- A text's global gives it. -/"""),
])
edit('compiled.lean',[
("  | .quotient => none\n","  | .quotient | .shift_left | .shift_right => none\n"),
("  | text : m.texts.lookup t","  /-- a constant kept where it was computed first -/\n  | kept : keep ∈ m.kept → Compiled m size gives false (.arm :: labels) slots [keep.form] [.int] code after → Compiled m size gives last labels slots [keep.form] [.int] (kept_code keep code) slots\n  | text : m.texts.lookup t"),
("/-- This code runs these forms in turn, leaving","""/-- A constant's code: what the module keeps, or what this gives, kept from now on. -/
def kept_code (keep : Keep) (code : List instr) : List instr :=
  [.GLOBAL_GET keep.filled, .IF (._RESULT (some (.numtype (.inn .I64)))) [.GLOBAL_GET keep.held] (code ++ [.GLOBAL_SET keep.held, .CONST (.I32 1), .GLOBAL_SET keep.filled, .GLOBAL_GET keep.held])]

/-- This code runs these forms in turn, leaving"""),
])
edit('sound.lean',[
("  helpers : ∀ operation takes signature,","  kept : ∀ keep ∈ signatures.kept, ∀ state, Language.Forms.Ends program state keep.form state (.value (.int keep.value))\n  helpers : ∀ operation takes signature,"),
("  | text known =>\n    intro d","""  | kept known inner ih =>
    intro d state s locals stack rest final outcome low ready good h
    obtain ⟨c, member, is_value, at_held, at_filled⟩ := carries.serves.kept _ known
    obtain ⟨apart, one, two, yes, is_held, is_filled, is_yes, stands⟩ := heap.kept ready c member
    have means := carries.kept _ known state
    have h := global_ends at_filled is_filled h
    rw [is_yes] at h
    obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
    refine Meets.arm ?_ (kept_values body values_nil) leaves h id
    split at body
    · refine (ih low ready good body).then id fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
      cases stand1 with | cons value none =>
      cases none
      cases value with | @int word _ holds =>
      obtain ⟨rfl, same⟩ := give1.ends.same means
      cases same
      obtain ⟨_, one, two, _, is_held, is_filled, _⟩ := heap.kept later1.1 c member
      have own : Own heap.cases heap.holder heap.types heap.constants heap.holds s1 (s1.keeping c one two word) := .keep member (is_value ▸ holds) is_held is_filled
      have later : heap.Later s1 (s1.keeping c one two word) := Own.later later1.1 own (fun _ _ there _ => there) ⟨[], (List.append_nil _).symm⟩
      have quiet : heap.Quiet s1 (s1.keeping c one two word) := ⟨later, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      have h := global_put (stack := []) at_held is_held h
      have h := straight_ends (code := [.CONST (.I32 1)]) (stack := []) (stack' := [number (.I32 1)]) (locals := locals1) rfl h
      have h := global_put (stack := []) (kept := two) at_filled (by simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, apart, is_filled]) h
      have h := global_ends (stack := []) (kept := { one with VALUE := int64 word }) at_held (by
        have inside := (Array.getElem?_eq_some_iff.mp is_held).1
        simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm apart, inside]) h
      exact .inl ⟨_, s1.keeping c one two word, locals1, _, [_], give1, (Stands.int (later.2.1 _ _ holds)).all, later1.trans later, (good1.quiet quiet).fewer inner.grows, h⟩
    · next there =>
      obtain ⟨word, is, holds⟩ := stands there
      have body := global_ends (stack := []) at_held is_held body
      rw [is] at body
      exact .inl ⟨state, s, locals, _, [_], .cons means .nil, (Stands.int (is_value ▸ holds)).all, .same ready, good, body⟩
  | text known =>
    intro d"""),
])
