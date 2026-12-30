/- The functions a compiler puts beside a program's own: the ones that raise, join two texts and spell an int. Where a module has them is found from its places, and that each has the code the
   theorems about it speak of is told by equations a kernel computes. -/
import halves
namespace Language.Wasm
open _root_.Wasm
variable [Hosted] {module : module_} {imported : Nat} {s : store} {m : moduleinst}

/-- The module's own function at this place, behind so many that are imported. -/
def own_function (module : module_) (imported : Nat) (place : funcidx) : func := (module.funcs[place.toNat - imported]?).getD ⟨0, [], []⟩
/-- It is there, takes and gives so many values, has so many variables and this code. -/
structure Written (module : module_) (imported : Nat) (place : funcidx) (takes gives declared : Nat) (code : List instr) : Prop where
  own : decide (imported ≤ place.toNat) = true
  there : module.funcs[place.toNat - imported]? = some ⟨(own_function module imported place).typeidx_, (own_function module imported place).locals, code⟩
  typed : function_written (written_types module.types) (own_function module imported place).typeidx_ takes gives = true
  counted : (own_function module imported place).locals.length = declared
theorem Written.coded {place : funcidx} {takes gives declared : Nat} {code : List instr} (is : Installation s m module imported) (written : Written module imported place takes gives declared code) : Coded s.FUNCS m place takes gives declared code :=
  written.counted ▸ coded_from is (of_decide_eq_true written.own) written.there written.typed

/-! ### Where they are -/

/-- The first function a code calls, and the one it ends in a call of, outside of its blocks. -/
def called_first (code : List instr) : funcidx := (code.findSome? fun | .CALL x => some x | _ => none).getD 0
def called_last (code : List instr) : funcidx := (code.findSome? fun | .RETURN_CALL x => some x | _ => none).getD 0
/-- The function called in a choice of a code that is made with nothing but its result on the stack: it gives what is to be written over. -/
def called_owner (code : List instr) : funcidx := (code.findSome? fun | .IF _ [_, .CALL x] _ => some x | _ => none).getD 0
/-- The branches of the last choice of a code. -/
def last_choice (code : List instr) : List instr × List instr := match code.getLast? with
  | some (.IF _ yes no) => (yes, no)
  | _ => ([], [])
def choice_type (code : List instr) : valtype := (code.findSome? fun | .IF (._RESULT (some gives)) _ _ => some gives | _ => none).getD (.numtype (.inn .I64))
/-- The rounds of the loops a code has, one after the other. -/
def rounds (code : List instr) : List (List instr) := code.filterMap fun | .BLOCK _ (.LOOP _ round :: _) => some round | _ => none
/-- Where the module has a text's struct and the array of its bytes. -/
def Places.texting (places : Places) : Listing := places.spelling.getD ⟨0, 0⟩

section
variable (module : module_) (imported : Nat) (places : Places) (place : funcidx)
abbrev body_of : List instr := (own_function module imported place).body
/-- The type of the function that raises, and that of the tag it throws with. -/
def thrown_type : typeidx := match module.tags with | ⟨._IDX x⟩ :: _ => x | _ => 0
/-- The function that joins two texts copies their bytes with one, and that has another give the text its own bytes before they are written over. -/
def copier : funcidx := called_first (body_of module imported place)
structure Joiner : Prop where
  joins : Written module imported place 2 1 5 (joining_code places.texting (places.carrier .sum) (copier module imported place))
  copies : Written module imported (copier module imported place) 5 0 8 (copying_code places.texting (places.carrier .difference) (called_owner (body_of module imported (copier module imported place))))
/-- The function that spells an int turns it below nothing and has another write its digits, in two loops: one counts them, one writes them. -/
abbrev spelling_choice : List instr × List instr := last_choice (body_of module imported place)
def writer : funcidx := called_first (last_choice (spelling_choice module imported place).2).1
abbrev writing : List (List instr) := rounds (body_of module imported (writer module imported place))
def last_digit : funcidx := called_first ((writing module imported place).getLastD [])
def without_last : funcidx := called_first ((writing module imported place).headD [])
def remaindering : funcidx := called_last (body_of module imported (last_digit module imported place))
def quotienting : funcidx := called_last (body_of module imported (without_last module imported place))
def opposite : funcidx := called_first (body_of module imported place)
def joiner : funcidx := match (last_choice (spelling_choice module imported place).2).1.getLast? with | some (.CALL x) => x | _ => 0
/-- The data with the minus: the text it makes where the int is below nothing. -/
def minus : dataidx := ((last_choice (spelling_choice module imported place).2).1.findSome? fun | .ARRAY_NEW_DATA _ data => some data | _ => none).getD 0
structure Speller : Prop where
  spelled : places.spelling = some places.texting
  joined : places.join.contains (joiner module imported place) = true
  negative : (places.literals.under "-").contains (minus module imported place) = true
  numerals : places.texts.lookup "0123456789" = some ((places.texts.lookup "0123456789").getD 0)
  last : Written module imported (last_digit module imported place) 2 1 0 [.LOCAL_GET 0, .LOCAL_GET 1, .RETURN_CALL (remaindering module imported place)]
  remainder : Written module imported (remaindering module imported place) 2 1 3 (remainder_code (last_choice (body_of module imported (remaindering module imported place))).1 (places.carrier .remainder))
  tenth : Written module imported (without_last module imported place) 1 1 3 (tens_code (places.carrier .difference) (last_digit module imported place) (quotienting module imported place))
  quotient : Written module imported (quotienting module imported place) 2 1 6 (quotient_code (last_choice (body_of module imported (quotienting module imported place))).1 places.carrier)
  opposes : Written module imported (opposite module imported place) 1 1 0 (not_code (choice_type (body_of module imported (opposite module imported place))))
  writes : Written module imported (writer module imported place) 1 1 16 (negated_code places.texting places.carrier (last_digit module imported place) (without_last module imported place) (called_owner ((writing module imported place).getLastD [])) ((places.texts.lookup "0123456789").getD 0))
  tells : Written module imported place 1 1 4 (told_code places.texting places.carrier (opposite module imported place) (called_last (spelling_choice module imported place).1) (writer module imported place) (joiner module imported place) (minus module imported place)
    (choice_type (body_of module imported place)))
/-- The function that raises throws what it was given with the module's first tag. -/
abbrev raising_code : List instr := [.LOCAL_GET 0, .LOCAL_GET 0, .THROW 0]
structure Raiser : Prop where
  raises : Written module imported place 1 0 0 raising_code
  tagged : function_written (written_types module.types) (thrown_type module) 2 0 = true
/-- The function that compares two texts puts the texts it is given in variables of its own and then does what the forms of the runtime's comparing say. -/
structure Comparer (signatures : Module) : Prop where
  own : decide (imported ≤ place.toNat) = true
  there : module.funcs[place.toNat - imported]? = some ⟨(own_function module imported place).typeidx_, (own_function module imported place).locals, oneText ++ (body_of module imported place).drop oneText.length⟩
  typed : function_written (written_types module.types) (own_function module imported place).typeidx_ 2 1 = true
  compares : compared signatures (own_function module imported place).locals ((body_of module imported place).drop oneText.length) = true
end
/-- A module has a helper once, or twice where it is joined of two. -/
theorem each_of_one {α : Type} {holds : α → Prop} {places : List α} {none_ : α} (is : places = [places.headD none_]) (one : holds (places.headD none_)) : ∀ place ∈ places, holds place :=
  fun _ member => List.mem_singleton.mp (is ▸ member) ▸ one
theorem each_of_two {α : Type} {holds : α → Prop} {places : List α} {none_ : α} (is : places = [places.headD none_, places.getLastD none_]) (one : holds (places.headD none_)) (two : holds (places.getLastD none_)) :
    ∀ place ∈ places, holds place := fun _ member => by
  rw [is] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact one
  · exact List.mem_singleton.mp member ▸ two

/-- The function at this place is such a one, or hands on so many values to the function its code calls, which is. -/
inductive Helping (module : module_) (imported count : Nat) (helper : funcidx → Prop) (place : funcidx) : Prop where
  | itself : helper place → Helping module imported count helper place
  | hands : Written module imported place count 1 0 (handing_code count (called_first (body_of module imported place))) → helper (called_first (body_of module imported place)) → Helping module imported count helper place

/-! ### So they do what they are for -/

theorem Helping.relayed {count : Nat} {helper : funcidx → Prop} {place : funcidx} (helping : Helping module imported count helper place) (is : Installation s m module imported) : ∃ x, Relayed s.FUNCS m count place x ∧ helper x := by
  cases helping with
  | itself here => exact ⟨_, .inl rfl, here⟩
  | hands written there => exact ⟨_, .inr (written.coded is), there⟩

theorem Joiner.joining {places : Places} {place : funcidx} (is : Installation s m module imported) (joiner : Joiner module imported places place) : Joining s.FUNCS m places.texting place := ⟨_, _, _, _, joiner.joins.coded is, joiner.copies.coded is⟩
theorem Raiser.raising {place : funcidx} (is : Installation s m module imported) (raiser : Raiser module imported place)
    (tag : (tag_z (s, ⟨#[], m⟩) 0).bind (as_deftype ·.TYPE) = m.TYPES[(thrown_type module).toNat]?) : Layout.Raising s.FUNCS m s place :=
  raising_from is (of_decide_eq_true raiser.raises.own) ((List.eq_nil_of_length_eq_zero raiser.raises.counted) ▸ raiser.raises.there) raiser.raises.typed tag raiser.tagged
theorem Comparer.comparing {signatures : Module} {place : funcidx} (is : Installation s m module imported) (comparer : Comparer module imported place signatures) : Layout.Compares s.FUNCS m signatures place :=
  compares_from is (of_decide_eq_true comparer.own) comparer.there comparer.typed comparer.compares
theorem Speller.telling {places : Places} {place : funcidx} (is : Installation s m module imported) (speller : Speller module imported places place) : Telling s.FUNCS m places place :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, speller.spelled, List.contains_iff_mem.mp speller.joined, Table.mem_under (List.contains_iff_mem.mp speller.negative), speller.numerals, ⟨_, _, _, _, speller.last.coded is, speller.remainder.coded is, speller.tenth.coded is, speller.quotient.coded is⟩,
    speller.opposes.coded is, speller.writes.coded is, speller.tells.coded is⟩

/-! ### Which of them hand on -/

/-- The module's own function at this place hands on so many values, as far as is seen of its code. -/
def hands_written (module : module_) (imported count : Nat) (place : funcidx) : Bool :=
  decide (imported ≤ place.toNat) && match module.funcs[place.toNat - imported]? with
  | some ⟨type, [], [.LOCAL_GET a, .CALL _]⟩ => count == 1 && a == 0 && function_written (written_types module.types) type 1 1
  | some ⟨type, [], [.LOCAL_GET a, .LOCAL_GET b, .CALL _]⟩ => count == 2 && a == 0 && b == 1 && function_written (written_types module.types) type 2 1
  | _ => false
theorem hands_from {count : Nat} {place : funcidx} (check : hands_written module imported count place = true) : Written module imported place count 1 0 (handing_code count (called_first (body_of module imported place))) := by
  obtain ⟨own, check⟩ := Bool.and_eq_true_iff.mp check
  split at check <;> try cases check
  · next type a y there =>
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨rfl, rfl⟩, typed⟩ := check
    have is : own_function module imported place = ⟨type, [], [.LOCAL_GET 0, .CALL y]⟩ := by rw [own_function, there]; rfl
    exact ⟨own, by rw [body_of, is]; exact there, by rw [is]; exact typed, by rw [is]; rfl⟩
  · next type a b y there =>
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, typed⟩ := check
    have is : own_function module imported place = ⟨type, [], [.LOCAL_GET 0, .LOCAL_GET 1, .CALL y]⟩ := by rw [own_function, there]; rfl
    exact ⟨own, by rw [body_of, is]; exact there, by rw [is]; exact typed, by rw [is]; rfl⟩
/-- What is told of a place by looking is told of it, or of the one it hands on to. -/
def helping (module : module_) (imported count : Nat) (check : funcidx → Bool) (place : funcidx) : Bool :=
  check place || (hands_written module imported count place && check (called_first (body_of module imported place)))
theorem helping_from {count : Nat} {check : funcidx → Bool} {helper : funcidx → Prop} (right : ∀ {place}, check place = true → helper place) {place : funcidx} (is : helping module imported count check place = true) : Helping module imported count helper place := by
  rcases Bool.or_eq_true_iff.mp is with here | there
  · exact .itself (right here)
  · have ⟨hands, there⟩ := Bool.and_eq_true_iff.mp there
    exact .hands (hands_from hands) (right there)
rests_on Raiser.raising
rests_on Comparer.comparing
rests_on Joiner.joining
rests_on Speller.telling
end Language.Wasm
