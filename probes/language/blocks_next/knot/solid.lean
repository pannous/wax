/- A term that is whole and names only what is declared: it stays so when more is declared. -/
import fielding
import growing
import unnesting
namespace Language.Kernel
open Language.Forms
set_option maxHeartbeats 1000000

/-- The term is whole under this many binders, and each constant in it is declared. -/
def Solid (world : World) (types : List Term) : Nat → Term → Prop
  | depth, .bound index => index < depth
  | _, .free id => ∃ type, typedBy types id = some type
  | _, .constant id levels => ∃ declared, world.declared id = some declared ∧ levels.length = declared.levels.length
  | depth, .apply one other => Solid world types depth one ∧ Solid world types depth other
  | depth, .lambda domain body | depth, .pi domain body => Solid world types depth domain ∧ Solid world types (depth + 1) body
  | depth, .letIn type value body => Solid world types depth type ∧ Solid world types depth value ∧ Solid world types (depth + 1) body
  | depth, .projection _ field of => 0 < field ∧ Solid world types depth of
  | _, .numeral value => 0 ≤ value
  | _, .large limbs => ∃ parts : List Nat, limbs = parts.map Int.ofNat ∧ Bounded parts ∧ Topped parts ∧ 0 < worth parts
  | _, _ => True

variable {world larger : World} {types types' : List Term}
theorem Solid.fit {term : Term} : ∀ {depth}, Solid world types depth term → Fit world types depth term := by
  induction term with
  | constant => rintro _ ⟨declared, is, long⟩ other is'; cases is.symm.trans is'; exact long
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.founded {term : Term} : ∀ {depth}, Solid world types depth term → term.Founded world := by
  induction term with
  | constant => rintro _ ⟨declared, is, long⟩ part among; simp only [Term.named, List.mem_singleton] at among; subst among; exact ⟨declared, is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩ part is; simp only [Term.named, List.mem_append] at is; exact is.elim (ih a part) (jh b part)
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩ part is; simp only [Term.named, List.mem_append] at is; exact is.elim (·.elim (ih a part) (jh b part)) (kh c part)
  | projection _ _ _ ih => exact fun h => ih h.2
  | _ => intro _ _ part is; simp [Term.named] at is
theorem Fit.solid {term : Term} (founded : term.Founded world) : ∀ {depth}, Fit world types depth term → Solid world types depth term := by
  induction term with
  | constant id levels => intro _ h; obtain ⟨declared, is⟩ := founded (id, levels.length) (by simp [Term.named]); exact ⟨declared, is, h _ is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b, kh (fun part is => founded part (by simp [Term.named, is])) c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih founded a⟩
  | _ => exact fun h => h
theorem Solid.deeper {term : Term} : ∀ {depth more}, Solid world types depth term → depth ≤ more → Solid world types more term := by
  induction term with
  | bound => exact fun h le => Nat.lt_of_lt_of_le h le
  | apply _ _ ih jh => exact fun ⟨a, b⟩ le => ⟨ih a le, jh b le⟩
  | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ le => ⟨ih a le, jh b (Nat.succ_le_succ le)⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ le => ⟨ih a le, jh b le, kh c (Nat.succ_le_succ le)⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ le => ⟨one, ih a le⟩
  | _ => exact fun h _ => h
theorem Solid.placed {values : List Term} (all : ∀ value ∈ values, Solid world types 0 value) {term : Term} : ∀ {depth}, Solid world types (depth + values.length) term → Solid world types depth (term.placed values depth) := by
  induction term with
  | bound index =>
    intro depth h
    simp only [Solid] at h
    simp only [Term.placed]
    split
    · assumption
    · split
      · next low =>
        obtain ⟨value, is⟩ : ∃ value, values[values.length - 1 - (index - depth)]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [is]; exact (all _ (List.mem_of_getElem? is)).deeper (Nat.zero_le _)
      · omega
  | apply _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩; exact ⟨ih a, jh (by rwa [Nat.add_right_comm] at b)⟩
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; exact ⟨ih a, jh b, kh (by rwa [Nat.add_right_comm] at c)⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.given (names : List String) (levels : List Level) {term : Term} : ∀ {depth}, Solid world types depth term → Solid world types depth (term.given names levels) := by
  induction term with
  | constant => rintro depth ⟨declared, is, long⟩; exact ⟨declared, is, by rw [List.length_map]; exact long⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.enclosed (id : Int) (constant : Bool) {term : Term} : ∀ {depth}, Solid world types depth term → Solid world types (depth + 1) (term.enclosed id constant depth) := by
  induction term with
  | bound => exact fun h => Nat.lt_succ_of_lt h
  | free => intro depth h; simp only [Term.enclosed]; split <;> first | exact Nat.lt_succ_self _ | exact h
  | constant => intro depth h; simp only [Term.enclosed]; split <;> first | exact Nat.lt_succ_self _ | exact h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.applied {depth : Nat} {given : List Term} (all : ∀ value ∈ given, Solid world types depth value) : ∀ {function : Term}, Solid world types depth function → Solid world types depth (function.applied given) := by
  induction given with
  | nil => exact fun h => h
  | cons value given ih => exact fun h => ih (fun value at_ => all value (List.mem_cons_of_mem _ at_)) (function := .apply _ value) ⟨h, all value (List.mem_cons_self ..)⟩
theorem Solid.parts {depth : Nat} {given : List Term} : ∀ {function : Term}, Solid world types depth (function.applied given) → Solid world types depth function ∧ ∀ value ∈ given, Solid world types depth value := by
  induction given with
  | nil => exact fun h => ⟨h, by simp⟩
  | cons value given ih =>
    intro function h
    obtain ⟨⟨a, b⟩, all⟩ := ih (function := .apply function value) h
    exact ⟨a, fun value at_ => (List.mem_cons.mp at_).elim (· ▸ b) (all value)⟩
theorem Solid.under (count : Nat) : ∀ {term : Term} {depth}, Solid world types depth term → Solid world types (depth + count) (term.under count) := by
  induction count with
  | zero => intro term depth h; cases term <;> exact h
  | succ count ih =>
    intro term depth h
    cases term with
    | pi _ body => have := ih (term := body) h.2; rwa [Nat.add_right_comm] at this
    | _ => exact h.deeper (Nat.le_add_right _ _)

theorem Solid.over {function : Bool} {entered : List (Int × Term)} {body : Term} (domains : ∀ one ∈ entered, Solid world types 0 one.2) (fits : Solid world types 0 body) : Solid world types 0 (Term.over function entered body) := by
  induction entered with
  | nil => exact fits
  | cons one rest ih =>
    have ih := (ih fun one among => domains one (List.mem_cons_of_mem _ among)).enclosed one.1 false
    have domain := domains one List.mem_cons_self
    cases function <;> exact ⟨domain, ih⟩
theorem Solid.still {term : Term} (more : Later (typedBy types) (typedBy types')) : ∀ {depth}, Solid world types depth term → Solid world types' depth term := by
  induction term with
  | free => rintro _ ⟨type, is⟩; exact ⟨type, more is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.wider (within : world.Within larger) {term : Term} {depth : Nat} (h : Solid world types depth term) : Fit larger types depth term := h.fit.wider within h.founded
rests_on Solid.wider
rests_on Solid.placed
theorem Since.solid {s : Site} {objects after : List Object} (h : Since world types s objects types' after) {term : Term} {depth : Nat} (is : Solid world types depth term) : Solid world types' depth term := is.still h.kept
