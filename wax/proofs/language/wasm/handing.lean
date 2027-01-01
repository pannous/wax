/- A function that only hands on: it calls another with the values it was called with, and gives what that one gives. A module joined of two has such functions, where the one asks for what the
   other has. What the called function does, the calling one does. -/
import joining
namespace Language.Wasm
open _root_.Wasm
variable [Hosted] {functions : Array funcinst} {m : moduleinst} {x y : funcidx} {count : Nat}

/-- The values a function was called with, on the stack as they were. -/
def given_again (count : Nat) : List instr := (List.range count).map fun i => .LOCAL_GET (UInt32.ofNat i)
/-- The code of a function that hands on its values to this one. -/
def handing_code (count : Nat) (y : funcidx) : List instr := given_again count ++ [.CALL y]
/-- The function at one place hands on so many values to the one at another. -/
def Relays (functions : Array funcinst) (m : moduleinst) (count : Nat) (x y : funcidx) : Prop := Coded functions m x count 1 0 (handing_code count y)
/-- Calls of the function at one place are done by the one at another: it is that one, or hands on to it. -/
def Relayed (functions : Array funcinst) (m : moduleinst) (count : Nat) (x y : funcidx) : Prop := x = y ∨ Relays functions m count x y

/-- A call of a function that hands on is, inside of it, a call of the other; where that ends with a value, the outer call does. -/
theorem Relays.call (relays : Relays functions m count x y) (at_y : m.FUNCS[y.toNat]? = some address') {arguments : List val} (size : arguments.length = count)
    (again : straight (arguments.reverse.map some).toArray [] (given_again count) = some ((arguments.reverse.map some).toArray, arguments)) :
    ∃ address callee takes gives, m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = count ∧
      ∀ {d} {s : store} {own under type rest after outcome}, s.FUNCS = functions → Within d (s, own) (under ++ pushed arguments ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
        ∃ lower own' type' between inside, lower ≤ d ∧ Within lower (s, own') ([] ++ pushed arguments ++ [.REF_FUNC_ADDR address']) [.CALL_REF type'] between inside ∧
          ∀ {s' : store} {u : val}, Within lower (s', own') ([] ++ [val_to_instr u]) [] between inside → Within d (s', own) (under ++ [val_to_instr u]) rest after outcome := by
  obtain ⟨address, callee, takes, gives, place, declared, at_address, found, home, typed, many, one, code, none_⟩ := relays
  refine ⟨address, callee, takes, gives, at_address, found, typed, many, fun kept h => ?_⟩
  cases List.eq_nil_of_length_eq_zero none_
  obtain ⟨lower, between, inside, less, body, _, valued, _⟩ := reference_ends (arguments := arguments.reverse) (by rw [kept]; exact found) typed code (by simp [size, many]) h
  rw [home, List.map_nil, List.append_nil] at body
  obtain ⟨type', body⟩ := call_reference at_y (straight_ends (stack := []) again body)
  refine ⟨lower, _, type', between, inside, Nat.le_of_lt less, by simpa using body, fun {s' u} ends => ?_⟩
  obtain ⟨rfl, rfl⟩ := ends_done ends
  simpa using (valued [u] one.symm (.inl (by simp))).higher (Nat.le_of_lt less)

variable {heap : Heap functions}
theorem Relays.joins (relays : Relays functions m 2 x y) (joins : heap.Joins m y) : heap.Joins m x := by
  obtain ⟨address', at_y, does⟩ := joins
  obtain ⟨address, _, _, _, _, _, at_address, _⟩ := id relays
  refine ⟨address, at_address, fun {d s own under v w a b type rest after outcome} short ready one two h => ?_⟩
  obtain ⟨_, _, _, _, at_address', _, _, _, call⟩ := relays.call at_y (arguments := [w, v]) rfl rfl
  cases at_address.symm.trans at_address'
  obtain ⟨_, _, _, _, _, _, inner, back⟩ := call (heap.functions_kept ready) h
  obtain ⟨s', u, quiet, is, ends⟩ := does short ready one two inner
  exact ⟨s', u, quiet, is, back ends⟩
theorem Relays.equates (relays : Relays functions m 2 x y) (equates : heap.Equates m y) : heap.Equates m x := by
  obtain ⟨address', at_y, does⟩ := equates
  obtain ⟨address, _, _, _, _, _, at_address, _⟩ := id relays
  refine ⟨address, at_address, fun {d s own under v w a b type rest after outcome} short ready one two h => ?_⟩
  obtain ⟨_, _, _, _, at_address', _, _, _, call⟩ := relays.call at_y (arguments := [w, v]) rfl rfl
  cases at_address.symm.trans at_address'
  obtain ⟨_, _, _, _, _, less, inner, back⟩ := call (heap.functions_kept ready) h
  obtain ⟨s', quiet, ends⟩ := does (Nat.le_trans less short) ready one two inner
  exact ⟨s', quiet, back ends⟩
theorem Relays.tells (relays : Relays functions m 1 x y) (tells : heap.Tells m y kind spelling) : heap.Tells m x kind spelling := by
  obtain ⟨address', _, _, _, at_y, _, _, _, does⟩ := tells
  obtain ⟨address, callee, takes, gives, _, _, at_address, found, _, typed, one, _⟩ := id relays
  refine ⟨address, callee, takes, gives, at_address, found, typed, one, fun {d s own under word n type rest after outcome} is ready holds h => ?_⟩
  obtain ⟨_, _, _, _, at_address', _, _, _, call⟩ := relays.call at_y (arguments := [int64 word]) rfl rfl
  cases at_address.symm.trans at_address'
  obtain ⟨_, _, _, _, _, _, inner, back⟩ := call (heap.functions_kept ready) h
  obtain ⟨s', u, quiet, spelled, ends⟩ := does is ready holds inner
  exact ⟨s', u, quiet, spelled, back ends⟩
theorem Relays.computes (relays : Relays functions m 2 x y) (computes : heap.Computes m y asked right) : heap.Computes m x asked right := by
  obtain ⟨address', at_y, does⟩ := computes
  obtain ⟨address, _, _, _, _, _, at_address, _⟩ := id relays
  refine ⟨address, at_address, fun {d s own under one two a b type rest after outcome} short asks ready holds holds' h => ?_⟩
  obtain ⟨_, _, _, _, at_address', _, _, _, call⟩ := relays.call at_y (arguments := [int64 two, int64 one]) rfl rfl
  cases at_address.symm.trans at_address'
  obtain ⟨_, _, _, _, _, less, inner, back⟩ := call (heap.functions_kept ready) h
  obtain ⟨s', v, quiet, is, ends⟩ := does (Nat.le_trans less short) asks ready holds holds' inner
  exact ⟨s', v, quiet, is, back ends⟩
theorem Relays.counts (relays : Relays functions m 1 x y) (counts : heap.Counts m y ints) : heap.Counts m x ints := by
  obtain ⟨address', at_y, does⟩ := counts
  obtain ⟨address, _, _, _, _, _, at_address, _⟩ := id relays
  refine ⟨address, at_address, fun {d s own under v type rest after outcome n} short among spelled ready is h => ?_⟩
  obtain ⟨_, _, _, _, at_address', _, _, _, call⟩ := relays.call at_y (arguments := [v]) rfl rfl
  cases at_address.symm.trans at_address'
  obtain ⟨_, _, _, _, _, less, inner, back⟩ := call (heap.functions_kept ready) h
  obtain ⟨s', word, quiet, holds, ends⟩ := does (Nat.le_trans less short) among spelled ready is inner
  exact ⟨s', word, quiet, holds, by simpa using back (by simpa using ends)⟩
theorem Relayed.computes (relayed : Relayed functions m 2 x y) (computes : heap.Computes m y asked right) : heap.Computes m x asked right := relayed.elim (fun same => same ▸ computes) (·.computes computes)
theorem Relayed.counts (relayed : Relayed functions m 1 x y) (counts : heap.Counts m y ints) : heap.Counts m x ints := relayed.elim (fun same => same ▸ counts) (·.counts counts)
theorem Relayed.joins (relayed : Relayed functions m 2 x y) (joins : heap.Joins m y) : heap.Joins m x := relayed.elim (fun same => same ▸ joins) (·.joins joins)
theorem Relayed.equates (relayed : Relayed functions m 2 x y) (equates : heap.Equates m y) : heap.Equates m x := relayed.elim (fun same => same ▸ equates) (·.equates equates)
theorem Relayed.tells (relayed : Relayed functions m 1 x y) (tells : heap.Tells m y kind spelling) : heap.Tells m x kind spelling := relayed.elim (fun same => same ▸ tells) (·.tells tells)
rests_on Relayed.computes
rests_on Relayed.counts
rests_on Relayed.joins
rests_on Relayed.equates
rests_on Relayed.tells
end Language.Wasm
