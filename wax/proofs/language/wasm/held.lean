/- The function that sees to it that the memory holds the bytes a program asks for: it does what the form says of it. -/
import helpers
import crossing
namespace Language.Wasm
open _root_.Wasm Language.Words Language.Host
open Language.Forms (Value State heldBefore)
variable [Hosted] {functions : Array funcinst} {heap : Heap functions}
set_option linter.unusedSectionVars false

/-- Its code: the pages that are missing, and that many more where some are. -/
def held_code : List instr :=
  [.CONST (.I32 (UInt32.ofNat (page + heldBefore))), .LOCAL_GET 0, narrow, .BINOP (.inn .I32) (.int .ADD), .CONST (.I32 (UInt32.ofNat page)), .BINOP (.inn .I32) (.int (.DIV .U)), .MEMORY_SIZE 0,
    .BINOP (.inn .I32) (.int .SUB), .LOCAL_TEE 1, .CONST (.I32 0), .RELOP (.inn .I32) (.int (.GT .S)), .IF (._RESULT none) [.LOCAL_GET 1, .MEMORY_GROW 0, .DROP] []]

theorem divided32 {a b : u32} (some_ : b ≠ 0) : binopTyped (.inn .I32) (.int (.DIV .U)) (.I32 a) (.I32 b) = [.I32 (a / b)] := by
  show (Option.toList (if b == 0 then none else some (a / b))).map numval.I32 = _
  simp [some_]
theorem above32 (a b : u32) : relopTyped (.inn .I32) (.int (.GT .S)) (.I32 a) (.I32 b) = boolToU32 (decide (int32_signed a > int32_signed b)) := rfl

/-- The pages missing, as the machine counts them. -/
theorem missing {wanted there : Nat} (few : wanted < 2 ^ 16) (few' : there ≤ 65536) :
    decide (int32_signed (UInt32.ofNat wanted - UInt32.ofNat there) > int32_signed 0) = decide (there < wanted) ∧ (there < wanted → (UInt32.ofNat wanted - UInt32.ofNat there).toNat = wanted - there) := by
  have both : (UInt32.ofNat wanted - UInt32.ofNat there).toNat = (2 ^ 32 - there + wanted) % 2 ^ 32 := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show there < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show wanted < 2 ^ 32 by omega)]
  refine ⟨decide_eq_decide.mpr ?_, fun less => by rw [both]; omega⟩
  have signed (w : u32) : int32_signed w = if 2 * w.toNat < 2 ^ 32 then (w.toNat : Int) else w.toNat - 2 ^ 32 := by
    simp only [int32_signed]; split <;> split <;> omega
  rw [signed, signed, both]
  simp only [show (0 : u32).toNat = 0 from rfl]
  split <;> simp <;> omega

/-- The function whose code this is does the operation. -/
theorem held_operates {m : moduleinst} {callee : funcinst} (at_memory : m.MEMS[0]? = some heap.memory) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 1 ∧ gives.length = 0) (code : callee.CODE = .wasm ⟨place, [⟨.numtype (.inn .I32)⟩], held_code⟩) (home : callee.MODULE = m) :
    heap.Operates m x "memory_held" [.int] .nothing := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => ?_⟩
  cases stands with | cons count none =>
  cases none
  rcases count.whole with ⟨n, word, rfl, rfl, holds⟩ | ⟨n, rfl⟩; rotate_left; · exact .inl (past (by rfl) (.inl rfl))
  by_cases few : 0 ≤ n ∧ n < 2 ^ 31; rotate_left; · exact .inl (past (by simp only [Language.Forms.outside, ite_eq_right few]) (.inr rfl))
  have does : state.operate "memory_held" [.int n] = ({ state with world := state.world.grown ((page + heldBefore + n.toNat) / page) }, .value .nothing) :=
    borders (by simp only [Language.Forms.outside, ite_eq_left few])
  have low := low_same ready holds ⟨few.1, by omega⟩
  obtain ⟨lower, between, inside, _, body, fallen, gone, _⟩ := reference_ends (arguments := [int64 word]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  let wanted := (page + heldBefore + n.toNat) / page
  have few_wanted : wanted < 2 ^ 16 := by simp only [wanted, page, heldBefore]; omega
  have asked : (UInt32.ofNat (page + heldBefore) + word.toUInt32) / UInt32.ofNat page = UInt32.ofNat wanted := by
    apply UInt32.toNat_inj.mp
    rw [low, UInt32.toNat_div, UInt32.toNat_add]
    simp only [UInt32.toNat_ofNat', wanted, page, heldBefore]
    rw [show 65536 % 2 ^ 32 = 65536 from rfl, show (65536 + 16) % 2 ^ 32 = 65552 from rfl]; omega
  let locals : Locals := #[some (int64 word), some (number (.I32 0))]
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) (pushed []) (held_code.take 6 ++ held_code.drop 6) between inside := by
    have empty : default_val (.numtype (.inn .I32)) = some (number (.I32 0)) := rfl
    simpa [locals, held_code, empty] using body
  have body := looks_ends (locals' := locals) (stack' := [number (.I32 (UInt32.ofNat wanted))]) (by
    rw [← asked]; looking [held_code, locals, divided32 (show UInt32.ofNat page ≠ 0 by decide)]) body
  obtain ⟨pages, size, few_pages, body⟩ := size_ends (rest := held_code.drop 7) objects.outside at_memory body
  obtain ⟨tells, missing_⟩ := missing few_wanted few_pages
  let more := UInt32.ofNat wanted - UInt32.ofNat pages
  have body := looks_ends (locals := locals) (stack := [number (.I32 (UInt32.ofNat pages)), number (.I32 (UInt32.ofNat wanted))]) (locals' := #[some (int64 word), some (number (.I32 more))]) (stack' := [number (.I32 (boolToU32 (decide (pages < wanted))))])
    (code := [.BINOP (.inn .I32) (.int .SUB), .LOCAL_TEE 1, .CONST (.I32 0), .RELOP (.inn .I32) (.int (.GT .S))]) (rest := [.IF (._RESULT none) [.LOCAL_GET 1, .MEMORY_GROW 0, .DROP] []]) (by
    rw [← tells]; looking [locals, less32, above32, more]) body
  obtain ⟨mid, ending, given, chosen, leaves, body⟩ := choice_ends body
  have grown : ∃ s' : Memory, heap.Calm s s' ∧ heap.outside s' (state.world.grown wanted) ∧ mid.1 = s'.tostore ∧ ending = .values [] := by
    by_cases less : pages < wanted
    · rw [decide_eq_true less, ite_eq_right (by decide)] at chosen
      have chosen := looks_ends (locals := #[some (int64 word), some (number (.I32 more))]) (locals' := #[some (int64 word), some (number (.I32 more))]) (stack := []) (stack' := [number (.I32 more)]) (code := [.LOCAL_GET 1]) (rest := [.MEMORY_GROW 0, .DROP]) (by looking []) (by simpa using chosen)
      obtain ⟨memories, answer, outside, chosen⟩ := grow_ends objects.outside at_memory size chosen
      have chosen := looks_ends (locals := #[some (int64 word), some (number (.I32 more))]) (stack := [number (.I32 answer)]) (locals' := #[some (int64 word), some (number (.I32 more))]) (stack' := []) (code := [.DROP]) (rest := []) (by looking []) chosen
      obtain ⟨rfl, rfl⟩ := ends_done chosen
      rw [show pages + more.toNat = wanted by rw [missing_ less]; omega] at outside
      exact ⟨{ s with MEMS := memories, DATAS := s.DATAS }, heap.border ready objects.outside outside ⟨#[], by simp⟩, outside, rfl, rfl⟩
    · rw [decide_eq_false less, ite_eq_left (by decide)] at chosen
      obtain ⟨rfl, rfl⟩ := ends_done chosen
      refine ⟨s, .same ready, ?_, rfl, rfl⟩
      have : state.world.grown wanted = state.world := by
        have enough : wanted * page - state.world.memory.length = 0 := by rw [size]; exact Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right _ (by omega))
        simp [World.grown, enough]
      rw [this]; exact objects.outside
  obtain ⟨s', calm, outside, at_, rfl⟩ := grown
  cases leaves
  obtain ⟨rfl, rfl⟩ := ends_done (by simpa using body)
  refine .inr ⟨s', calm.later, by rw [does]; exact objects.calm calm outside, .inl ⟨.nothing, [], by rw [does], .nothing, ?_⟩⟩
  rw [← at_]
  exact (gone [] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt ‹_›)
rests_on held_operates
end Language.Wasm
