/- What a raise that is caught comes to: the emitted code of a `try` takes the exception with its two values, asks whether the value raised
   is a text, which it always is, and keeps it in the handler's variable. -/
import patterns
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
variable {functions : Array funcinst} {heap : Heap functions}

/-- A block with nothing on the stack runs its body under its label, of as many values as its type says. -/
theorem typed_block_ends {z : state} (typed : blocktype_ z type = some (none_, results)) (h : Within d z [] (.BLOCK type body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower z [] body between inside ∧ LeavesLabel results.length [] inside given ∧ Within lower between [] (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨values, takes, gives, is, _, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases typed.symm.trans is
  obtain ⟨rfl, none_⟩ := List.append_eq_nil_iff.mp shape.symm
  rw [none_] at h
  obtain ⟨_, _, _, _, less, body, leaves, h⟩ := label_ends h
  exact ⟨_, _, _, _, less, body, leaves, h⟩

/-- The type of the block that ends with what was raised: of no parameters and two results. -/
theorem caught_type {z : state} (is : z.2.MODULE.TYPES[place.toNat]? = some type) (expands : expanddt type = some (.FUNC [] [a, b])) : blocktype_ z (._IDX place) = some ([], [a, b]) := by
  simp [blocktype_, show type_z z place = some type from is, expands]

/-- A test for the type a struct has says yes. -/
theorem test_ends {null : Option Null} {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (there : s.STRUCTS[address]? = some ⟨type, fields⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_TEST ⟨.REF null (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 1) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases (rfl : instr_is_ref (val_to_instr (.ref (.REF_STRUCT_ADDR address))) = some (.REF_STRUCT_ADDR address)).symm.trans is
  rcases more with rfl | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (number (.I32 1))) values_nil) h
  · exact absurd (known_ref typed valid (.struct_ (by show Option.map _ s.STRUCTS[address]? = _; rw [there]; rfl))) no

/-- An exception of the module's own tag is given to the first catch of that tag, with its values. -/
theorem catches {z : state} (known : z.2.MODULE.TAGS[x.toNat]? = some own) (there : z.1.EXNS[exception]? = some ⟨own, values⟩)
    (leaves : LeavesHandler z arity (.CATCH x label :: more) (.thrown exception) given) : given = vals_to_instrs values.toList ++ [.BR label] := by
  cases leaves with
  | thrown step =>
    generalize is : (z, [instr.HANDLER_ arity (.CATCH x label :: more) [.REF_EXN_ADDR exception, .THROW_REF]]) = start at step
    cases step
    case throw_ref_handler_catch found at_tag same => cases is; cases there.symm.trans found; rfl
    case throw_ref_handler_next no => cases is; exact absurd ⟨_, _, there, known, rfl⟩ no
    case return_call_ref_handler before rest type =>
      simp only [Prod.mk.injEq, List.cons.injEq, instr.HANDLER_.injEq, and_true] at is
      have : instr.RETURN_CALL_REF type ∈ [instr.REF_EXN_ADDR exception, .THROW_REF] := by rw [is.2.2.2]; simp
      simp at this
    case throw_ref_instrs => have := congrArg (List.length ·.2) is; simp at this; omega
    all_goals first | cases is; done | have := congrArg (List.getLast? ·.2) is; simp at this

/-- The code that takes what was raised: its text and its value put in locals, the value asked for its type and kept as a text. -/
def caught_code (text : typeidx) (thrown : tagidx) (value said place : localidx) : List instr :=
  [.LOCAL_SET value, .LOCAL_SET said, .LOCAL_GET value, .REF_TEST ⟨.REF (some .NULL) (.typeuse (._IDX text)), rfl⟩, .TESTOP (.inn .I32) .EQZ,
    .IF (._RESULT none) [.LOCAL_GET said, .LOCAL_GET value, .THROW thrown] [], .LOCAL_GET value, .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX text)), rfl⟩, .LOCAL_SET place]
/-- It keeps the text. -/
theorem caught_ends {s : Memory} {m : moduleinst} {stack : List val} (serves : heap.Serves m places room) (spelled : places.spelling = some made) (ready : heap.ready s) (is : heap.text s v t)
    (sizes : value.toNat < locals.size ∧ said.toNat < locals.size ∧ place.toNat < locals.size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: v :: stack)) (caught_code made.place x value said place ++ rest) after outcome) :
    Within d (s, ⟨((locals.set! value.toNat (some v)).set! said.toNat (some v)).set! place.toNat (some v), m⟩) (pushed stack) rest after outcome := by
  rw [serves.spelling] at spelled
  obtain ⟨_, type, _, is_type, _, structs, valid⟩ := serves.spelled _ spelled
  obtain ⟨address, type', array, start, size, more, held, rfl, at_struct, is_type', _⟩ := heap.text_there spelled ready is
  cases is_type.symm.trans is_type'
  generalize kept : (Array.set! (Array.set! locals value.toNat _) said.toNat _) = locals'
  have at_value : At locals' value (.ref (.REF_STRUCT_ADDR address)) := by
    subst kept
    by_cases same : said.toNat = value.toNat
    · rw [show said = value from UInt32.toNat_inj.mp same]; exact at_same (by rw [size_set]; exact sizes.1)
    · exact at_other (fun is => same (by rw [is])) (at_same sizes.1)
  have reads : straight locals' stack [.LOCAL_GET value] = some (locals', .ref (.REF_STRUCT_ADDR address) :: stack) := by simp only [straight]; rw [show locals'[value.toNat]? = _ from at_value]
  have h := straight_ends (code := [.LOCAL_SET value, .LOCAL_SET said]) (locals' := locals') (stack' := stack) (by subst kept; simp [straight, sizes]) h
  have h := straight_ends (code := [.LOCAL_GET value]) reads h
  have h := test_ends structs.1 valid at_struct h
  have h := straight_ends (code := [.TESTOP (.inn .I32) .EQZ]) (stack' := number (.I32 0) :: stack) rfl h
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  obtain ⟨rfl, rfl⟩ := ends_done (stack := []) (by simpa using body)
  cases leaves
  have h := straight_ends (code := [.LOCAL_GET value]) reads h
  have h := cast_ends structs.1 valid at_struct h
  exact straight_ends (code := [.LOCAL_SET place]) (locals' := locals'.set! place.toNat _) (by subst kept; simp [straight, sizes]) h
end Language.Wasm
