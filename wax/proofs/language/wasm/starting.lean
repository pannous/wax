/- What a module's start leaves in the store: the store the specification's instantiation makes of the module, with the globals its start
   function then writes, the texts and structs it makes and the table it fills. The start is code without jumps, so a function computes what it leaves. -/
import texts
import types
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

theorem next_word {k : Nat} (few : k + 1 < 2 ^ 32) : numval.ofBits .I32 ((numval.I32 (UInt32.ofNat k)).toBits + 1) = .I32 (UInt32.ofNat (k + 1)) := by
  simp only [numval.ofBits, numval.toBits, numval.I32.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_one]
  omega
theorem word_bits {k : Nat} (few : k < 2 ^ 32) : (numval.I32 (UInt32.ofNat k)).toBits.toNat = k := by
  simp only [numval.toBits, UInt64.toNat_ofNat', UInt32.toNat_ofNat']; omega

/-- A segment put into a table that has room for just it, from some place on, once the places before have what the segment has. -/
theorem table_filled {m : moduleinst} {segment : eleminst} {earlier : Array ref_} (at_table : m.TABLES[x.toNat]? = some a) (at_segment : m.ELEMS[y.toNat]? = some b) (few : earlier.size + segment.REFS.size < 2 ^ 32) :
    ∀ {left k d : Nat} {s : store} {refs : Array ref_} {stack : List val}, k + left = segment.REFS.size → refs.size = earlier.size + segment.REFS.size → (∀ i < earlier.size + k, refs[i]? = (earlier ++ segment.REFS)[i]?) →
      s.ELEMS[b]? = some segment → s.TABLES[a]? = some ⟨type, refs⟩ →
      Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat left)) :: number (.I32 (UInt32.ofNat k)) :: number (.I32 (UInt32.ofNat (earlier.size + k))) :: stack)) (.TABLE_INIT x y :: rest) after outcome →
      Within d ({ s with TABLES := s.TABLES.set! a ⟨type, earlier ++ segment.REFS⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  intro left
  induction left with
  | zero =>
    intro k d s refs stack all size same there table h
    obtain ⟨under, held, between, given, shape, ⟨i, j, n, kind, rfl, is_kind, rfl, rule⟩, h⟩ := follows.ends rfl rfl h
    have shape : pushed stack ++ [instr.CONST (.I32 (UInt32.ofNat (earlier.size + k))), .CONST (.I32 (UInt32.ofNat k)), .CONST (.I32 (UInt32.ofNat 0))] = under ++ [.CONST i, .CONST (.I32 j), .CONST (.I32 n)] := by simpa [val_to_instr] using shape
    obtain ⟨rfl, same'⟩ := List.append_inj' shape rfl
    simp only [List.cons.injEq, instr.CONST.injEq, numval.I32.injEq, and_true] at same'
    obtain ⟨rfl, rfl, rfl⟩ := same'
    obtain rfl : refs = earlier ++ segment.REFS := Array.ext_getElem? fun i => by
      by_cases low : i < earlier.size + k
      · exact same i low
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by rw [Array.size_append]; omega)]
    have unchanged : s.TABLES.set! a ⟨type, earlier ++ segment.REFS⟩ = s.TABLES := by
      apply Array.ext_getElem?; intro i
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      split
      · next is => subst is; split
                   · exact table.symm
                   · next no => simp [Array.getElem?_eq_none (Nat.le_of_not_lt no)] at table
      · rfl
    rcases rule with ⟨rfl, table', segment', found, found', wrong⟩ | ⟨_, ⟨_, rfl⟩ | ⟨no, _⟩⟩
    · simp only [table_z, at_table, Option.bind_eq_bind, Option.bind_some, table, Option.some.injEq] at found
      simp only [elem_z, at_segment, Option.bind_eq_bind, Option.bind_some, there, Option.some.injEq] at found'
      subst found found'
      rw [word_bits (by omega)] at wrong
      simp only [UInt32.toNat_ofNat', Array.size_append] at wrong
      omega
    · rw [unchanged]; exact h
    · exact absurd rfl no
  | succ left ih =>
    intro k d s refs stack all size same there table h
    obtain ⟨under, held, between, given, shape, ⟨i, j, n, kind, rfl, is_kind, rfl, rule⟩, h⟩ := follows.ends rfl rfl h
    have shape : pushed stack ++ [instr.CONST (.I32 (UInt32.ofNat (earlier.size + k))), .CONST (.I32 (UInt32.ofNat k)), .CONST (.I32 (UInt32.ofNat (left + 1)))] = under ++ [.CONST i, .CONST (.I32 j), .CONST (.I32 n)] := by simpa [val_to_instr] using shape
    obtain ⟨rfl, same'⟩ := List.append_inj' shape rfl
    simp only [List.cons.injEq, instr.CONST.injEq, numval.I32.injEq, and_true] at same'
    obtain ⟨rfl, rfl, rfl⟩ := same'
    have is_kind : kind.toNumtype = .I32 := is_kind.symm
    rcases rule with ⟨rfl, table', segment', found, found', wrong⟩ | ⟨_, ⟨none, _⟩ | ⟨_, segment', r, found, item, rfl⟩⟩
    · simp only [table_z, at_table, Option.bind_eq_bind, Option.bind_some, table, Option.some.injEq] at found
      simp only [elem_z, at_segment, Option.bind_eq_bind, Option.bind_some, there, Option.some.injEq] at found'
      subst found found'
      rw [word_bits (by omega)] at wrong
      simp only [UInt32.toNat_ofNat', Array.size_append] at wrong
      omega
    · have := congrArg UInt32.toNat none
      simp only [UInt32.toNat_ofNat', UInt32.toNat_zero] at this
      omega
    · simp only [elem_z, at_segment, Option.bind_eq_bind, Option.bind_some, there, Option.some.injEq] at found
      subst found
      rw [is_kind, next_word (by omega)] at h
      have h := one_more (v := number (.I32 (UInt32.ofNat (earlier.size + k)))) (stack := stack) h
      have h := one_more (v := .ref r) h
      obtain ⟨under, held, between, given, shape, ⟨i, value, r', table', rfl, is_ref, found, rule⟩, h⟩ := follows.ends rfl rfl h
      have shape : pushed stack ++ [instr.CONST (.I32 (UInt32.ofNat (earlier.size + k))), val_to_instr (.ref r)] = under ++ [.CONST i, value] := by simpa [val_to_instr] using shape
      obtain ⟨rfl, same'⟩ := List.append_inj' shape rfl
      simp only [List.cons.injEq, instr.CONST.injEq, and_true] at same'
      obtain ⟨rfl, rfl⟩ := same'
      obtain rfl : r = r' := by cases r <;> simpa [val_to_instr, ref_to_instr, instr_is_ref, instr_is_val] using is_ref
      simp only [table_z, at_table, Option.bind_eq_bind, Option.bind_some, table, Option.some.injEq] at found
      subst found
      rw [word_bits (by omega)] at rule
      rcases rule with ⟨past, _⟩ | ⟨low, put, rfl⟩
      · simp only at past; omega
      simp only [with_table, at_table, Option.bind_eq_bind, Option.bind_some, table, Option.pure_def, Option.some.injEq] at put
      subst put
      have item : segment.REFS[k]? = some r := by simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)] using item
      have step (n : Nat) (low : n + 1 < 2 ^ 32) : UInt32.ofNat n + 1 = UInt32.ofNat (n + 1) := by
        apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]; omega
      have back : UInt32.ofNat (left + 1) - 1 = UInt32.ofNat left := by rw [← step left (by omega)]; exact UInt32.add_sub_cancel _ _
      rw [step k (by omega), back] at h
      have h := one_more (v := number (.I32 (UInt32.ofNat (earlier.size + k + 1)))) (stack := stack) h
      have h := one_more (v := number (.I32 (UInt32.ofNat (k + 1)))) h
      have h := one_more (v := number (.I32 (UInt32.ofNat left))) h
      have inside : a < s.TABLES.size := (Array.getElem?_eq_some_iff.mp table).1
      have there' : ({ s with TABLES := s.TABLES.set! a ⟨type, refs.set! (earlier.size + k) r⟩ } : store).TABLES[a]? = some ⟨type, refs.set! (earlier.size + k) r⟩ := by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]
      have h := ih (k := k + 1) (s := { s with TABLES := s.TABLES.set! a ⟨type, refs.set! (earlier.size + k) r⟩ }) (refs := refs.set! (earlier.size + k) r) (by omega) (by simpa using size) (fun i less => by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · next is => subst is; rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; first | exact item.symm | (split; exact item.symm; omega)
        · exact same i (by omega)) there there' h
      simpa using h

/-- A value written in a constant expression, and a function named in one. -/
def initial : expr → Option val
  | [.CONST n] => some (number n)
  | [.REF_NULL _] => some (.ref .REF_NULL_ADDR)
  | _ => none
def referred (m : moduleinst) : expr → Option ref_
  | [.REF_FUNC x] => (m.FUNCS[x.toNat]?).map .REF_FUNC_ADDR
  | [.REF_NULL _] => some .REF_NULL_ADDR
  | _ => none

/-- One instruction that asks the machine for no memory. -/
def Modest (code : expr) : Prop := ∃ e, code = [e] ∧ (instr_is_val e ≠ none ∨ (∃ type, e = .REF_NULL type) ∨ ∃ x, e = .REF_FUNC x)
theorem not_refused {start next : List instr} (refused : Refused start next) : ¬ Modest start := by
  induction refused with
  | grow => rintro ⟨e, same, _⟩; simp at same
  | @among inner _ under _ _ inside _ ih =>
    rintro ⟨e, same, which⟩
    have some_inside : inner ≠ [] := by
      intro none
      have more : ∀ {start next : List instr}, Refused start next → start ≠ [] := by
        intro _ _ refused
        induction refused with
        | grow => simp
        | among _ _ ih => simpa using fun _ no => absurd no ih
        | _ => simp
      exact more inside none
    simp only [List.append_eq_singleton_iff] at same
    exact ih ⟨e, by simp_all, which⟩
  | _ => rintro ⟨e, same, which⟩; cases same; simp [instr_is_val] at which
theorem modest_steps {start stop : config} (steps : Steps start stop) : Modest start.2 → ∃ n, Takes n start stop := by
  induction steps with
  | refl => exact fun _ => ⟨0, .none⟩
  | @trans now next _ step _ ih =>
    intro modest
    have kept : ¬ Refused now.2 next.2 := fun refused => not_refused refused modest
    obtain ⟨e, same, which⟩ := modest
    have after : Modest next.2 := by
      rcases which with value | ⟨type, rfl⟩ | ⟨x, rfl⟩
      · exact absurd (same ▸ values_cons value values_nil) (values_rest step)
      · obtain ⟨under, held, given, shape, gives, rfl, _, rfl⟩ := own_follows step kept values_nil same
        obtain rfl : under = [] := by simpa using shape.symm
        exact ⟨_, gives, .inl (by simp [instr_is_val])⟩
      · obtain ⟨under, held, given, shape, gives, _, _, rfl, _, rfl⟩ := own_follows step kept values_nil same
        obtain rfl : under = [] := by simpa using shape.symm
        exact ⟨_, gives, .inl (by simp [instr_is_val])⟩
    obtain ⟨n, run⟩ := ih after
    exact ⟨_, .step (.own step kept) run⟩
theorem initial_modest (is : initial e = some v) : Modest e := by
  unfold initial at is
  split at is
  · exact ⟨_, rfl, .inl (by simp [instr_is_val])⟩
  · exact ⟨_, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  · cases is
theorem referred_modest (is : referred m e = some r) : Modest e := by
  unfold referred at is
  split at is
  · exact ⟨_, rfl, .inr (.inr ⟨_, rfl⟩)⟩
  · exact ⟨_, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  · cases is

theorem evaluated {z z' : state} (modest : Modest e) (h : Eval_expr z e z' vs) : ∃ d, Within d z [] e z' (.values (vals_to_instrs vs)) := by
  obtain ⟨steps⟩ := h
  obtain ⟨n, run⟩ := modest_steps steps modest
  exact ⟨_, by simpa [finished] using ends_of_steps (result := .VALS vs.reverse) run (by simp [result_to_instrs])⟩
theorem one_left {z z' : state} {v w : val} (h : Within d z [val_to_instr v] [] z' (.values (vals_to_instrs [w]))) : z' = z ∧ w = v := by
  obtain ⟨rfl, same⟩ := ends_done h
  simp only [Outcome.values.injEq, vals_to_instrs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  exact ⟨rfl, one_value same⟩
theorem initial_is {z z' : state} (is : initial e = some v) (h : Eval_expr z e z' [w]) : z' = z ∧ w = v := by
  obtain ⟨d, h⟩ := evaluated (initial_modest is) h
  unfold initial at is
  split at is
  · cases is; exact one_left (one_more (stack := []) h)
  · cases is; exact one_left (null_ends h)
  · cases is
theorem referred_is {z z' : state} (is : referred z.2.MODULE e = some r) (h : Eval_expr z e z' [.ref r']) : z' = z ∧ r' = r := by
  obtain ⟨d, h⟩ := evaluated (referred_modest is) h
  unfold referred at is
  split at is
  · next x =>
    obtain ⟨address, known, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨under, held, between, given, shape, ⟨address', known', rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
    obtain rfl : under = [] := by simpa using shape.symm
    cases known.symm.trans known'
    obtain ⟨a, b⟩ := one_left (v := .ref (.REF_FUNC_ADDR address)) (one_more (stack := []) h)
    exact ⟨a, by cases b; rfl⟩
  · cases is
    obtain ⟨a, b⟩ := one_left (v := .ref .REF_NULL_ADDR) (null_ends h)
    exact ⟨a, by cases b; rfl⟩
  · cases is

/-- The globals of a module whose constants are written: each has the value written for it. The module gets them twice, first for the expressions that read them. -/
theorem globals_are {z z' : state} (h : Evalglobals z types es z' vs) : ∀ {known}, es.mapM initial = some known →
    vs = known ∧ z'.1 = { z.1 with GLOBALS := z.1.GLOBALS ++ ((types.zip known).map fun (type, v) => ⟨type, v⟩).toArray } ∧ z'.2.MODULE.FUNCS = z.2.MODULE.FUNCS := by
  induction h with
  | nil => intro known is; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at is; subst is; simp
  | cons one made more ih =>
    intro known is
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨v, first, others, rest, rfl⟩ := is
    obtain ⟨same, rfl⟩ := initial_is first one
    subst same
    obtain ⟨rfl, store_is, functions⟩ := ih rest
    simp only [allocglobal, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    exact ⟨rfl, by rw [store_is]; simp, functions⟩
theorem references_are {z z' : state} (h : Evalexprs z es z' rs) : ∀ {known}, es.mapM (referred z.2.MODULE) = some known → z' = z ∧ rs = known := by
  induction h with
  | nil => intro known is; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at is; subst is; simp
  | cons one more ih =>
    intro known is
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨r, first, others, rest, rfl⟩ := is
    obtain ⟨rfl, rfl⟩ := referred_is first one
    obtain ⟨rfl, rfl⟩ := ih rest
    exact ⟨rfl, rfl⟩
theorem segments_are {z z' : state} (h : Evalexprss z ess z' rss) : ∀ {known}, ess.mapM (fun es => es.mapM (referred z.2.MODULE)) = some known → z' = z ∧ rss = known := by
  induction h with
  | nil => intro known is; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at is; subst is; simp
  | cons one more ih =>
    intro known is
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨r, first, others, rest, rfl⟩ := is
    obtain ⟨rfl, rfl⟩ := references_are one first
    obtain ⟨rfl, rfl⟩ := ih rest
    exact ⟨rfl, rfl⟩

/-- The code a module's start opens its table with: room for its functions, from where on, and the functions put there. -/
def tabling (kind : heaptype) (n : u32) (x : tableidx) (b : globalidx) (y : elemidx) : List instr :=
  [.REF_NULL kind, .CONST (.I32 n), .TABLE_GROW x, .GLOBAL_SET b, .GLOBAL_GET b, .CONST (.I32 0), .CONST (.I32 n), .TABLE_INIT x y]
/-- It puts its functions behind those the table has, and keeps where they begin, or it traps because the table did not grow. -/
theorem tabling_ends {s : store} {m : moduleinst} {segment : eleminst} {stack : List val} {type : tabletype} {refs : Array ref_} (at_table : m.TABLES[x.toNat]? = some a) (at_segment : m.ELEMS[y.toNat]? = some e) (few : refs.size + segment.REFS.size < 2 ^ 32 - 1)
    (there : s.ELEMS[e]? = some segment) (table : s.TABLES[a]? = some ⟨type, refs⟩) (count : n.toNat = segment.REFS.size) (at_global : m.GLOBALS[b.toNat]? = some g) (kept : s.GLOBALS[g]? = some held)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (tabling kind n x b y ++ rest) after outcome) :
    outcome = .trap ∨ Within d ({ s with TABLES := s.TABLES.set! a ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + segment.REFS.size) } }, refs ++ segment.REFS⟩, GLOBALS := s.GLOBALS.set! g { held with VALUE := number (.I32 (UInt32.ofNat refs.size)) } }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain rfl : n = UInt32.ofNat segment.REFS.size := by apply UInt32.toNat_inj.mp; rw [count, UInt32.toNat_ofNat']; omega
  simp only [tabling, List.cons_append, List.nil_append] at h
  obtain ⟨under, given, between, taken, shape, ⟨rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [List.append_nil] at shape; subst shape
  simp only [List.cons_append, List.nil_append] at h
  have h := one_more (v := .ref .REF_NULL_ADDR) (stack := stack) h
  have h := one_more (v := number (.I32 (UInt32.ofNat segment.REFS.size))) h
  obtain ⟨under, given, between, taken, shape, ⟨i, value, r, size, rfl, is_ref, is_kind, grows⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons] at shape
  obtain ⟨rfl, one, two⟩ := last_two shape
  cases one; cases two
  obtain rfl : ref_.REF_NULL_ADDR = r := by simpa [val_to_instr, ref_to_instr, instr_is_ref, instr_is_val] using is_ref
  have is_kind : size.toNumtype = .I32 := is_kind.symm
  rw [is_kind] at grows
  have at_place : g < s.GLOBALS.size := (Array.getElem?_eq_some_iff.mp kept).1
  rcases grows with ⟨table', grown, found, grows, put, rfl⟩ | ⟨rfl, rfl⟩
  · right
    simp only [table_z, at_table, Option.bind_eq_bind, Option.bind_some, table, Option.some.injEq] at found
    subst found
    simp only [growtable, word_bits (show segment.REFS.size < 2 ^ 32 by omega)] at grows
    split at grows
    · cases grows
      simp only [with_tableinst, at_table, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at put
      subst put
      rw [show numval.ofBits .I32 (UInt64.ofNat refs.size) = .I32 (UInt32.ofNat refs.size) by simp only [numval.ofBits, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show refs.size < 2 ^ 64 by omega)]] at h
      have h := one_more (v := number (.I32 (UInt32.ofNat refs.size))) (stack := stack) h
      generalize grew : s.TABLES.set! a _ = tables at h
      have grown_there : tables[a]? = some ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + segment.REFS.size) } }, refs ++ Array.replicate segment.REFS.size .REF_NULL_ADDR⟩ := by rw [← grew, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp table).1]
      have h := global_put (s := { s with TABLES := tables }) at_global kept h
      have h := global_ends (s := { s with TABLES := tables, GLOBALS := s.GLOBALS.set! g { held with VALUE := number (.I32 (UInt32.ofNat refs.size)) } }) (kept := { held with VALUE := number (.I32 (UInt32.ofNat refs.size)) }) at_global (by rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt at_place]) h
      have h := one_more (v := number (.I32 0)) h
      have h := one_more (v := number (.I32 (UInt32.ofNat segment.REFS.size))) h
      have h := table_filled (s := { s with TABLES := tables, GLOBALS := s.GLOBALS.set! g { held with VALUE := number (.I32 (UInt32.ofNat refs.size)) } }) (k := 0) (earlier := refs) (left := segment.REFS.size) (refs := refs ++ Array.replicate segment.REFS.size .REF_NULL_ADDR) (stack := stack) at_table at_segment (by omega) (by omega) (by simp) (fun i low => by rw [Array.getElem?_append_left (by omega), Array.getElem?_append_left (by omega)]) there grown_there (by rw [Nat.add_zero]; exact h)
      subst grew
      simpa using h
    · cases grows
  · left
    have h := one_more (v := number (.I32 4294967295)) (stack := stack) h
    have h := global_put at_global kept h
    have h := global_ends (kept := { held with VALUE := number (.I32 4294967295) }) at_global (by rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt at_place]) h
    have h := one_more (v := number (.I32 0)) h
    have h := one_more (v := number (.I32 (UInt32.ofNat segment.REFS.size))) h
    obtain ⟨under, given, between, taken, shape, ⟨i, j, n, size', rfl, is_kind', rfl, rule⟩, h⟩ := follows.ends rfl rfl h
    rcases rule with ⟨rfl, _⟩ | ⟨fits, _⟩
    · exact (ends_trap h).2
    · have shape : pushed stack ++ [instr.CONST (.I32 4294967295), .CONST (.I32 0), .CONST (.I32 (UInt32.ofNat segment.REFS.size))] = under ++ [.CONST i, .CONST (.I32 j), .CONST (.I32 n)] := by simpa [val_to_instr] using shape
      obtain ⟨_, same'⟩ := List.append_inj' shape rfl
      simp only [List.cons.injEq, instr.CONST.injEq, numval.I32.injEq, and_true] at same'
      obtain ⟨rfl, rfl, rfl⟩ := same'
      have := fits ⟨type, refs⟩ (by simp [table_z, at_table, table]) segment (by simp [elem_z, at_segment, there])
      have size : (UInt32.ofNat segment.REFS.size).toNat = segment.REFS.size := by rw [UInt32.toNat_ofNat']; omega
      simp [numval.toBits, size] at this; omega

/-- One instruction of a start's other code: constants, globals, structs and texts' bytes. The types are looked up as the module writes them. -/
def begun (sources : List subtype) (m : moduleinst) : store × List val → instr → Option (store × List val)
  | (s, stack), .CONST n => some (s, number n :: stack)
  | (s, stack), .REF_NULL _ => some (s, .ref .REF_NULL_ADDR :: stack)
  | (s, .num (.CONST b) :: .num (.CONST a) :: stack), .BINOP type operation => match binopTyped type operation a b with
    | [result] => some (s, number result :: stack)
    | _ => none
  | (s, stack), .GLOBAL_GET x => do
    let address ← m.GLOBALS[x.toNat]?
    let kept ← s.GLOBALS[address]?
    some (s, kept.VALUE :: stack)
  | (s, v :: stack), .GLOBAL_SET x => do
    let address ← m.GLOBALS[x.toNat]?
    let kept ← s.GLOBALS[address]?
    some ({ s with GLOBALS := s.GLOBALS.set! address { kept with VALUE := v } }, stack)
  | (s, stack), .STRUCT_NEW x => do
    let type ← m.TYPES[x.toNat]?
    match sources[x.toNat]? with
    | some (.SUB _ _ (.STRUCT fields)) => if fields.all (fun field => field.zt matches .valtype _) && fields.length ≤ stack.length then
        some ({ s with STRUCTS := s.STRUCTS ++ #[⟨type, ((stack.take fields.length).reverse.map .val).toArray⟩] }, .ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack.drop fields.length) else none
    | _ => none
  | (s, .num (.CONST (.I32 n)) :: .num (.CONST (.I32 i)) :: stack), .ARRAY_NEW_DATA x y => do
    let type ← m.TYPES[x.toNat]?
    let place ← m.DATAS[y.toNat]?
    let segment ← s.DATAS[place]?
    match sources[x.toNat]? with
    | some (.SUB _ _ (.ARRAY item)) => if item.zt = .packtype .I8 ∧ i = 0 ∧ n.toNat = segment.BYTES.data.toList.length then
        some ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, lettered segment.BYTES.data.toList⟩] }, .ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack) else none
    | _ => none
  | _, _ => none
theorem begun_ends {m : moduleinst} {sources : List subtype} (typed : Loaded sources m.TYPES.toList) {z z' : store × List val} (is : begun sources m z instruction = some z') (h : Within d (z.1, ⟨locals, m⟩) (pushed z.2) (instruction :: rest) after outcome) :
    Within d (z'.1, ⟨locals, m⟩) (pushed z'.2) rest after outcome := by
  unfold begun at is
  split at is
  · cases is; exact one_more (v := number _) h
  · cases is; rw [pushed_cons]; exact null_ends h
  · split at is <;> cases is
    next only => exact straight_ends (code := [.BINOP _ _]) (locals' := locals) (by simp [straight, only]) h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at is
    obtain ⟨address, a, kept, b, rfl⟩ := is
    exact global_ends a b h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at is
    obtain ⟨address, a, kept, b, rfl⟩ := is
    exact global_put a b h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨type, a, is⟩ := is
    split at is
    · next final supers fields written =>
      have expands := typed.expands written (Array.getElem?_toList.trans a)
      split at is
      · next good =>
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
        cases is
        exact struct_ends (vs := List.take fields.length _) (stack := List.drop fields.length _) a expands
            (fun field member => by
              obtain ⟨⟨_, zt⟩, inside, rfl⟩ := List.mem_map.mp member
              have := good.1 _ inside
              cases zt with
              | valtype v => first | exact ⟨_, rfl⟩ | rfl
              | packtype p => exact Bool.noConfusion this) (by simp [good.2]) (by rw [List.take_append_drop]; exact h)
      · cases is
    · cases is
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨type, a, place, b, segment, c, is⟩ := is
    split at is
    · next final supers item written =>
      have expands := typed.expands written (Array.getElem?_toList.trans a)
      split at is
      · next good =>
        obtain ⟨packed, rfl, count⟩ := good
        rw [← _root_.Wasm.ByteArray.toList_eq_data_toList] at count is
        cases is
        exact letters_ends ⟨a, _, expands, by rcases item with ⟨_, zt⟩; cases (packed : zt = _); rfl⟩ b c rfl count h
      · cases is
    · cases is
  · cases is
theorem all_begun {m : moduleinst} {sources : List subtype} (typed : Loaded sources m.TYPES.toList) : ∀ {code : List instr} {s : store} {stack : List val} {d}, code.foldlM (begun sources m) (s, stack) = some (s', stack') →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome → Within d (s', ⟨locals, m⟩) (pushed stack') rest after outcome := by
  intro code
  induction code with
  | nil => intro s stack d is h; cases is; exact h
  | cons first code ih =>
    intro s stack d is h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨⟨_, _⟩, one, is⟩ := is
    exact ih is (begun_ends typed (z := (s, stack)) one h)

/-! ### The module's functions in the store -/

theorem allocated_functions {m : moduleinst} : ∀ {types : List deftype} {codes : List funccode} {s : store}, types.length = codes.length →
    (allocfuncs s types codes (List.replicate codes.length m)).1 = { s with FUNCS := s.FUNCS ++ ((types.zip codes).map fun (type, code) => ⟨type, m, code⟩).toArray } := by
  suffices all : ∀ {types : List deftype} {codes : List funccode} {s : store} {addresses : List funcaddr}, types.length = codes.length →
      ((types.zip (codes.zip (List.replicate codes.length m))).foldl (fun (s, addrs) (dt, fc, mi) => let (s', a) := allocfunc s dt fc mi; (s', addrs ++ [a])) (s, addresses)).1 =
        { s with FUNCS := s.FUNCS ++ ((types.zip codes).map fun (type, code) => ⟨type, m, code⟩).toArray } by intro types codes s same; exact all same
  intro types
  induction types with
  | nil => intro codes s addresses _; simp
  | cons type types ih =>
    intro codes s addresses same
    cases codes with
    | nil => simp at same
    | cons code codes =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons]
      refine (ih (by simpa using same)).trans ?_
      simp [allocfunc]
/-- What allocates one thing after the other and adds no function leaves the functions as they were. -/
theorem functions_left {f : store × List β → α → store × List β} (same : ∀ z one, (f z one).1.FUNCS = z.1.FUNCS) : ∀ {all : List α} {z : store × List β}, (all.foldl f z).1.FUNCS = z.1.FUNCS := by
  intro all
  induction all with
  | nil => intro z; rfl
  | cons one all ih => intro z; exact ih.trans (same z one)
theorem read_at {f : α → Option β} : ∀ {all : List α} {found} {x : Nat} {one : α}, all.mapM f = some found → all[x]? = some one → ∃ other, found[x]? = some other ∧ f one = some other := by
  intro all
  induction all with
  | nil => intro found x one _ at_; simp at at_
  | cons first all ih =>
    intro found x one is at_
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨other, made, others, rest, rfl⟩ := is
    cases x with
    | zero => cases at_; exact ⟨other, rfl, made⟩
    | succ x => have := ih rest (x := x) (by simpa using at_); simpa using this
theorem read_size {f : α → Option β} : ∀ {all : List α} {found}, all.mapM f = some found → found.length = all.length := by
  intro all
  induction all with
  | nil => intro found is; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at is; subst is; rfl
  | cons one all ih =>
    intro found is
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨_, _, others, rest, rfl⟩ := is
    simp [ih rest]
/-- A module's functions stand in the store after those that were there, each with the module it is of. -/
theorem allocated {s s' : store} {module : module_} {m : moduleinst} (h : allocmodule s module eas values refs segments = some (s', m)) :
    ∃ s1 : store, ∃ types, s1.FUNCS = s.FUNCS ∧ (module.funcs.mapM fun f => (alloctypes module.types)[f.typeidx_.toNat]?) = some types ∧
      s' = { s1 with FUNCS := s1.FUNCS ++ ((types.zip (module.funcs.map funccode.wasm)).map fun (type, code) => (⟨type, m, code⟩ : funcinst)).toArray } ∧
      m.FUNCS = (funcsxa eas ++ (List.range module.funcs.length).map (· + s.FUNCS.size)).toArray ∧ m.TYPES = (alloctypes module.types).toArray := by
  simp only [allocmodule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨types, typed, exports, _, rfl, rfl⟩ := h
  have size : types.length = (module.funcs.map funccode.wasm).length := by rw [List.length_map]; exact read_size typed
  refine ⟨_, types, ?_, typed, ⟨by rw [show module.funcs.length = (module.funcs.map funccode.wasm).length by simp]; exact allocated_functions size, rfl, rfl⟩⟩
  simp only [allocelems, allocdatas, alloctables, allocmems, allocglobals, alloctags]
  iterate 6 (refine Eq.trans (functions_left ?_) ?_; · intro _ _; rfl)
  rfl

/-- What the first values may refer to: the functions, at the places they will have. -/
def functions_known (s : store) (module : module_) (eas : List externaddr) : moduleinst :=
  { TYPES := #[], TAGS := #[], GLOBALS := #[], MEMS := #[], TABLES := #[], FUNCS := (funcsxa eas ++ (List.range module.funcs.length).map (· + s.FUNCS.size)).toArray, DATAS := #[], ELEMS := #[], EXPORTS := #[] }
/-- The store and the module that the specification's instantiation of this module leaves before its start runs. -/
def loading (s : store) (module : module_) (eas : List externaddr) : Option (store × moduleinst) := do
  let values ← (module.globals.map (·.init)).mapM initial
  let refs ← (module.tables.map (·.init)).mapM (referred (functions_known s module eas))
  let segments ← (module.elems.map (·.init)).mapM fun es => es.mapM (referred (functions_known s module eas))
  allocmodule { s with GLOBALS := s.GLOBALS ++ (((module.globals.map (·.globaltype_)).zip values).map fun (type, v) => ⟨type, v⟩).toArray } module eas values refs segments
theorem referred_alike {m m' : moduleinst} (same : m.FUNCS = m'.FUNCS) : referred m = referred m' := by
  funext e; unfold referred; rw [same]
/-- Every instantiation of it leaves these, with a call of the start still to run where all its segments wait to be used. -/
theorem loading_is {s : store} {module : module_} (loads : Instantiate s module eas start) (is : loading s module eas = some (s', m)) (begins : module.start_ = some ⟨x⟩)
    (waits : module.elems.all (fun segment => segment.elemmode_ matches .PASSIVE) = true) (rests : module.datas.all (fun segment => segment.datamode_ matches .PASSIVE) = true) :
    start = ((s', ⟨#[], m⟩), [.CALL x]) := by
  cases loads
  rename_i refs_made segments_made is_store datas_run elems_run start_run globals_made _ globals_same tables_same datas_same elems_same start_same _ _ made first_is
  subst globals_same tables_same datas_same elems_same start_same is_store
  simp only [loading, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
  obtain ⟨values, values_are, refs, refs_are, segments, segments_are', is⟩ := is
  obtain ⟨rfl, store_is, functions⟩ := globals_are globals_made values_are
  have alike := referred_alike (m' := functions_known s module eas) (functions.trans (by rw [first_is]; rfl))
  rw [← alike] at refs_are segments_are'
  obtain ⟨rfl, rfl⟩ := references_are refs_made refs_are
  obtain ⟨same, rfl⟩ := segments_are segments_made segments_are'
  rw [← same] at store_is
  dsimp only at store_is
  rw [store_is, is] at made
  cases made
  have none_elems := elems_run.trans (b := _) (c := []) (List.flatMap_eq_nil_iff.mpr fun i _ => by
    have passive := List.all_eq_true.mp waits _ (List.getElem_mem i.isLt)
    simp only [runelem_, Fin.getElem_fin]
    revert passive
    cases module.elems[i.val].elemmode_ <;> simp)
  have none_datas := datas_run.trans (b := _) (c := []) (List.flatMap_eq_nil_iff.mpr fun i _ => by
    have passive := List.all_eq_true.mp rests _ (List.getElem_mem i.isLt)
    simp only [rundata_, Fin.getElem_fin]
    revert passive
    cases module.datas[i.val].datamode_ <;> simp)
  rw [none_elems, none_datas, start_run, begins]
  rfl
/-- A function of the module stands in the store at the place after those that were there, with the type it is written with. -/
theorem function_there {s s' : store} {module : module_} {m : moduleinst} (h : allocmodule s module eas values refs segments = some (s', m)) {x : Nat} {f : func} (own : (funcsxa eas).length ≤ x)
    (there : module.funcs[x - (funcsxa eas).length]? = some f) : ∃ address type, m.FUNCS[x]? = some address ∧ s'.FUNCS[address]? = some ⟨type, m, .wasm f⟩ ∧ m.TYPES[f.typeidx_.toNat]? = some type := by
  obtain ⟨s1, types, same, typed, rfl, functions, types_are⟩ := allocated h
  have few := (List.getElem?_eq_some_iff.mp there).1
  have size := read_size typed
  obtain ⟨type, at_type, is⟩ := read_at typed there
  refine ⟨x - (funcsxa eas).length + s.FUNCS.size, type, ?_, ?_, by rw [types_are, List.getElem?_toArray]; exact is⟩
  · rw [functions, List.getElem?_toArray, List.getElem?_append_right own]; simp [List.getElem?_range few]
  · show (s1.FUNCS ++ _)[_]? = _
    rw [same, Array.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
    have code : (module.funcs.map funccode.wasm)[x - (funcsxa eas).length]? = some (.wasm f) := by simp [there]
    have both : (types.zip (module.funcs.map funccode.wasm))[x - (funcsxa eas).length]? = some (type, .wasm f) := List.getElem?_zip_eq_some.mpr ⟨at_type, code⟩
    simp only [List.getElem?_toArray, List.getElem?_map, both, Option.map_some]
theorem begun_functions {m : moduleinst} {sources : List subtype} : ∀ {code : List instr} {z z' : store × List val}, code.foldlM (begun sources m) z = some z' → z'.1.FUNCS = z.1.FUNCS := by
  intro code
  induction code with
  | nil => intro z z' is; cases is; rfl
  | cons first code ih =>
    intro z z' is
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨between, one, is⟩ := is
    refine (ih is).trans ?_
    unfold begun at one
    split at one
    · cases one; rfl
    · cases one; rfl
    · split at one <;> cases one; rfl
    all_goals try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at one
    · obtain ⟨_, _, _, _, one⟩ := one; cases one; rfl
    · obtain ⟨_, _, _, _, one⟩ := one; cases one; rfl
    · obtain ⟨_, _, one⟩ := one
      split at one <;> try cases one
      split at one <;> cases one
      rfl
    · obtain ⟨_, _, _, _, _, _, one⟩ := one
      split at one <;> try cases one
      split at one <;> cases one
      rfl
    · cases one
/-- What a start leaves that first puts its functions into the table, if it does, and then runs through its other code. -/
def begin_ (sources : List subtype) (m : moduleinst) (s : store) (body : List instr) : Option (store × List val) :=
  match body with
  | .REF_NULL _ :: .CONST (.I32 n) :: .TABLE_GROW x :: .GLOBAL_SET b :: .GLOBAL_GET b' :: .CONST (.I32 i) :: .CONST (.I32 n') :: .TABLE_INIT x' y :: rest => do
    let table ← m.TABLES[x.toNat]?
    let place ← m.ELEMS[y.toNat]?
    let at_global ← m.GLOBALS[b.toNat]?
    let segment ← s.ELEMS[place]?
    let held ← s.GLOBALS[at_global]?
    let ⟨type, refs⟩ ← s.TABLES[table]?
    if b = b' ∧ i = 0 ∧ n = n' ∧ x = x' ∧ refs.size + segment.REFS.size < 2 ^ 32 - 1 ∧ n.toNat = segment.REFS.size then
      rest.foldlM (begun sources m) ({ s with TABLES := s.TABLES.set! table ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + segment.REFS.size) } }, refs ++ segment.REFS⟩, GLOBALS := s.GLOBALS.set! at_global { held with VALUE := number (.I32 (UInt32.ofNat refs.size)) } }, [])
    else none
  | body => body.foldlM (begun sources m) (s, [])
theorem begin_ends {m : moduleinst} {sources : List subtype} (typed : Loaded sources m.TYPES.toList) {s s' : store} (is : begin_ sources m s body = some (s', stack))
    (h : Within d (s, ⟨locals, m⟩) [] (body ++ rest) after outcome) : outcome = .trap ∨ Within d (s', ⟨locals, m⟩) (pushed stack) rest after outcome := by
  unfold begin_ at is
  split at is
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨table, at_table, place, at_segment, g, at_global, segment, there, held, kept, ⟨type, refs⟩, table_is, is⟩ := is
    split at is
    · next good =>
      obtain ⟨rfl, rfl, rfl, rfl, few, count⟩ := good
      rcases tabling_ends (stack := []) at_table at_segment few there table_is count at_global kept (by simpa [tabling] using h) with trap | h
      · exact .inl trap
      · exact .inr (all_begun typed is h)
    · cases is
  · exact .inr (all_begun typed is h)
theorem begin_functions {m : moduleinst} {sources : List subtype} {s s' : store} (is : begin_ sources m s body = some (s', stack)) : s'.FUNCS = s.FUNCS := by
  unfold begin_ at is
  split at is
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨table, at_table, place, at_segment, g, at_global, segment, there, held, kept, ⟨type, refs⟩, table_is, is⟩ := is
    split at is
    · exact begun_functions is
    · cases is
  · exact begun_functions is

theorem loading_allocates {s : store} (is : loading s module eas = some (s', m)) : ∃ values refs segments, allocmodule { s with GLOBALS := s.GLOBALS ++ (((module.globals.map (·.globaltype_)).zip values).map fun (type, v) => ⟨type, v⟩).toArray } module eas values refs segments = some (s', m) := by
  simp only [loading, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
  obtain ⟨values, _, refs, _, segments, _, is⟩ := is
  exact ⟨values, refs, segments, is⟩
/-- What a loaded module leaves in the store: its instantiation, then the run of its start. -/
def leaves (s : store) (module : module_) (eas : List externaddr) : Option (store × moduleinst) := do
  let (between, m) ← loading s module eas
  let start ← module.start_
  let f ← module.funcs[start.funcidx_.toNat - (funcsxa eas).length]?
  let (after, stack) ← begin_ (written_types module.types) m between f.body
  if stack = [] then some (after, m) else none
/-- What a module has to be for that to be so: its segments waiting to be used, its start a function of its own that takes and gives nothing. -/
def startable (module : module_) (imported : Nat) : Bool :=
  module.elems.all (fun segment => segment.elemmode_ matches .PASSIVE) && module.datas.all (fun segment => segment.datamode_ matches .PASSIVE) &&
    module.start_.any fun start => decide (imported ≤ start.funcidx_.toNat) && (module.funcs[start.funcidx_.toNat - imported]?).any fun f => (written_types module.types)[f.typeidx_.toNat]? matches some (.SUB _ _ (.FUNC [] []))
/-- Every finished run of an instantiation leaves just that, or it traps as the table did not grow. -/
theorem leaves_is {s : store} {module : module_} (loads : Instantiate s module eas start) (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) (fit : startable module (funcsxa eas).length = true)
    {result : _root_.Wasm.result} (run : Takes steps start stop) (final : stop.2 = result_to_instrs result) : result = .TRAP ∨ (stop.1 = (s', ⟨#[], m⟩) ∧ result = .VALS []) := by
  simp only [startable, Bool.and_eq_true] at fit
  obtain ⟨⟨waits, rests⟩, starts⟩ := fit
  simp only [leaves, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
  obtain ⟨⟨between, m'⟩, loaded, ⟨x⟩, begins, f, there, ⟨after, stack⟩, runs, is⟩ := is
  split at is <;> cases is
  next empty =>
  subst empty
  cases loading_is loads loaded begins waits rests
  rw [begins] at starts
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, there] at starts
  obtain ⟨own, written⟩ := starts
  split at written <;> try cases written
  next final' supers written =>
  obtain ⟨_, _, _, allocates⟩ := loading_allocates loaded
  obtain ⟨address, type, at_address, found, at_type⟩ := function_there allocates own there
  have typed : Loaded (written_types module.types) m'.TYPES.toList := by
    obtain ⟨_, _, _, _, _, _, is⟩ := allocated allocates; rw [is]; exact types_loaded types
  obtain ⟨_, called⟩ := call_reference (stack := []) at_address (ends_of_steps run final)
  obtain ⟨lower, inside, ending, _, body, fallen, back, _⟩ := reference_ends (under := []) (arguments := []) found (typed.expands written (Array.getElem?_toList.trans at_type)) rfl rfl called
  rcases begin_ends (rest := []) typed runs (by simpa using body) with rfl | body
  · have := (fallen (.inl rfl)).2; cases result <;> simp [finished] at this ⊢
  · obtain ⟨rfl, rfl⟩ := ends_done body
    obtain ⟨same, is⟩ := ends_done (back [] rfl (.inl rfl))
    refine .inr ⟨same, ?_⟩
    cases result <;> simp [finished, vals_to_instrs] at is ⊢
    exact is
rests_on leaves_is
end Language.Wasm
