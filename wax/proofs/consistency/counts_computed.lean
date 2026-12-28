/- The functions on counts that wax computes at once, as wax/kernel/counting.wax defines them by the counts' recursor: what each gives on two counts the rules reach without computing it at once. -/
import shortcuts
namespace Language.Kernel

/-- The ids of the counts, the truths and the int's two cases, with their recursors, and of the functions. -/
structure Counts where
  (number zero successor recursor truth yes no split int natural negative : Int)
  (predecessor is_zero add subtract multiply power compared equals at_most remainder divide difference : Int)
namespace Counts
variable (c : Counts)
def word (id : Int) : Term := .constant id []
def call (id : Int) (a b : Term) : Term := .apply (.apply (.constant id []) a) b
def next (of : Term) : Term := .apply (word c.successor) of
/-- A value of this type by a count: what it is at zero, and at the count after another from that and its own value. -/
def counted (type base step major : Term) : Term := .apply (.apply (.apply (.apply (.constant c.recursor [.successor .zero]) (.lambda (word c.number) type)) base) step) major
/-- A step of a count's value: a function of the count before, and of the value there. -/
def stepped (type body : Term) : Term := .lambda (word c.number) (.lambda type body)
/-- A count by a truth. -/
def branched (condition at_yes at_no : Term) : Term := .apply (.apply (.apply (.apply (.constant c.split [.successor .zero]) (.lambda (word c.truth) (word c.number))) at_no) at_yes) condition
def over (body : Term) : Term := .lambda (word c.number) body
def over_two (body : Term) : Term := c.over (c.over body)
/-- A function of every count, by a first count: at zero this function, at a count after another `first` at zero and what is before at the counts before. -/
def paired (type at_zero first major : Term) : Term := c.counted (.pi (word c.number) type) at_zero (c.stepped (.pi (word c.number) type) (c.over (c.counted type first (c.stepped type (.apply (.bound 3) (.bound 1))) (.bound 0)))) major
def from_zero : Term := c.over (c.counted (word c.int) (.apply (word c.natural) (word c.zero)) (c.stepped (word c.int) (.apply (word c.negative) (.bound 1))) (.bound 0))
/-- Each function's value. -/
def values : List (Int × Term) := [
  (c.predecessor, c.over (c.counted (word c.number) (word c.zero) (c.stepped (word c.number) (.bound 1)) (.bound 0))),
  (c.is_zero, c.over (c.counted (word c.truth) (word c.yes) (c.stepped (word c.truth) (word c.no)) (.bound 0))),
  (c.add, c.over_two (c.counted (word c.number) (.bound 1) (c.stepped (word c.number) (c.next (.bound 0))) (.bound 0))),
  (c.subtract, c.over_two (c.counted (word c.number) (.bound 1) (c.stepped (word c.number) (.apply (word c.predecessor) (.bound 0))) (.bound 0))),
  (c.multiply, c.over_two (c.counted (word c.number) (word c.zero) (c.stepped (word c.number) (call c.add (.bound 0) (.bound 3))) (.bound 0))),
  (c.power, c.over_two (c.counted (word c.number) (c.next (word c.zero)) (c.stepped (word c.number) (call c.multiply (.bound 0) (.bound 3))) (.bound 0))),
  (c.compared, .lambda (.pi (word c.number) (word c.truth)) (c.over (c.paired (word c.truth) (.bound 1) (word c.no) (.bound 0)))),
  (c.equals, c.over_two (.apply (call c.compared (word c.is_zero) (.bound 1)) (.bound 0))),
  (c.at_most, c.over_two (.apply (call c.compared (c.over (word c.yes)) (.bound 1)) (.bound 0))),
  (c.remainder, c.over_two (c.counted (word c.number) (word c.zero) (c.stepped (word c.number) (c.branched (call c.equals (c.next (.bound 0)) (.bound 2)) (word c.zero) (c.next (.bound 0)))) (.bound 1))),
  (c.divide, c.over_two (c.counted (word c.number) (word c.zero) (c.stepped (word c.number) (c.branched (call c.equals (c.next (call c.remainder (.bound 1) (.bound 2))) (.bound 2)) (c.next (.bound 0)) (.bound 0))) (.bound 1))),
  (c.difference, c.over_two (.apply (c.paired (word c.int) c.from_zero (.apply (word c.natural) (c.next (.bound 2))) (.bound 1)) (.bound 0)))]
def counting : Counting := ⟨word c.number, word c.zero, word c.successor, word c.yes, word c.no⟩
/-- What the counts' recursor computes to at zero, and at the count after another. -/
def at_zero : Term := .lambda (.pi (word c.number) (.sort (.parameter "motive level"))) (.lambda (.apply (.bound 0) (word c.zero)) (.lambda (.pi (word c.number) (.pi (.apply (.bound 2) (.bound 0)) (.apply (.bound 3) (c.next (.bound 1))))) (.bound 1)))
def at_next : Term := .lambda (.pi (word c.number) (.sort (.parameter "motive level"))) (.lambda (.apply (.bound 0) (word c.zero)) (.lambda (.pi (word c.number) (.pi (.apply (.bound 2) (.bound 0)) (.apply (.bound 3) (c.next (.bound 1))))) (.lambda (word c.number)
  (.apply (.apply (.bound 1) (.bound 0)) (.apply (.apply (.apply (.apply (.constant c.recursor [.parameter "motive level"]) (.bound 3)) (.bound 2)) (.bound 1)) (.bound 0))))))
/-- What a truth's recursor computes to at the case of this place, no before yes. -/
def at_truth (place : Nat) : Term := .lambda (.pi (word c.truth) (.sort (.parameter "motive level"))) (.lambda (.apply (.bound 0) (word c.no)) (.lambda (.apply (.bound 1) (word c.yes)) (.bound (1 - place))))
/-- A world that has them all, with their values. -/
structure In (world : World) : Prop where
  counting : world.counting = some c.counting
  recursor : ∃ type k, world.declared c.recursor = some ⟨["motive level"], type, .recursor ⟨c.number, [c.zero, c.successor], [0, 1], 3, 0, [c.at_zero, c.at_next], k⟩⟩
  split : ∃ type k, world.declared c.split = some ⟨["motive level"], type, .recursor ⟨c.truth, [c.no, c.yes], [0, 0], 3, 0, [c.at_truth 0, c.at_truth 1], k⟩⟩
  values : ∀ one ∈ c.values, ∃ type, world.declared one.1 = some ⟨[], type, .value one.2⟩
variable {c} {world : World}
/-- They are so where what is opaque is opened. -/
theorem In.opened {inside : Int → Option Term} (has : c.In world) : c.In (world.opened inside) where
  counting := has.counting
  recursor := let ⟨type, k, known⟩ := has.recursor; ⟨type, k, World.opened_still known nofun⟩
  split := let ⟨type, k, known⟩ := has.split; ⟨type, k, World.opened_still known nofun⟩
  values := fun one among => let ⟨type, known⟩ := has.values one among; ⟨type, World.opened_still known nofun⟩
/-- A term computes to this closed one, with no variable supposed. -/
def Gets (world : World) (one other : Term) : Prop := Becomes world .none one other ∧ other.frees = []
/-- What functions as written give on arguments put in. -/
def fed : Term → List Term → Term
  | .lambda _ body, one :: rest => fed (body.placed [one] 0) rest
  | f, rest => f.applied rest
namespace Gets
variable {a b t u v x y : Term}
theorem step (is : Becomes world .none a b) (bare : b.frees = []) (rest : Gets world b v) : Gets world a v := ⟨.past (by rw [bare]; exact fun _ => nofun) is rest.1, rest.2⟩
theorem here (bare : t.frees = []) : Gets world t t := ⟨.here _, bare⟩
theorem onward (one : Gets world a b) (rest : Gets world b v) : Gets world a v := step one.1 one.2 rest
theorem apply (one : Gets world a u) (other : Gets world b v) : Gets world (.apply a b) (.apply u v) := ⟨.apply one.1 other.1, by simp [Term.frees, one.2, other.2]⟩
theorem applied {arguments : List Term} : ∀ {f g : Term}, Gets world f g → (∀ one ∈ arguments, one.frees = []) → Gets world (f.applied arguments) (g.applied arguments) := by
  induction arguments with
  | nil => exact fun is _ => is
  | cons one rest ih => exact fun is bare => ih (is.apply (here (bare _ List.mem_cons_self))) fun other among => bare other (List.mem_cons_of_mem _ among)
theorem fed : ∀ {arguments : List Term} {f : Term}, f.frees = [] → (∀ one ∈ arguments, one.frees = []) → Gets world (f.applied arguments) (Counts.fed f arguments) := fun {arguments} => by
  induction arguments with
  | nil => intro f bare _; cases f <;> exact here bare
  | cons one rest ih =>
    intro f bare each
    have others : ∀ one ∈ rest, one.frees = [] := fun one among => each one (List.mem_cons_of_mem _ among)
    have here_ : Gets world (f.applied (one :: rest)) (f.applied (one :: rest)) := (here (t := .apply f one) (by simp [Term.frees, bare, each one List.mem_cons_self])).applied others
    cases f with
    | lambda domain body =>
      have within : (body.placed [one] 0).frees = [] := List.eq_nil_iff_forall_not_mem.mpr fun id is => by
        rcases Term.placed_frees is with is | ⟨_, among, is⟩
        · have : id ∈ (Term.lambda domain body).frees := List.mem_append_right _ is
          rw [bare] at this; cases this
        · cases List.mem_singleton.mp among; rw [each one List.mem_cons_self] at is; cases is
      exact (applied (g := body.placed [one] 0) ⟨.beta, within⟩ others).onward (ih within others)
    | _ => exact here_
end Gets
variable (has : c.In world)
include has
/-- One literal is another that is the same count. -/
theorem literal {count : Nat} {result : Term} (is : result.count = some count) : Gets world (.numeral count) result := by
  have bare : result.frees = [] := by cases result <;> first | rfl | cases is
  cases count with
  | zero => exact .step (.none has.counting rfl) rfl ⟨.first has.counting is, bare⟩
  | succ count => exact .step (.next has.counting (smaller := .numeral count) rfl rfl) rfl ⟨.successor has.counting is rfl, bare⟩
theorem next_gets {t : Term} {count : Nat} (is : Gets world t (.numeral count)) : Gets world (c.next t) (.numeral (count + 1 : Nat)) := (Gets.apply (a := word c.successor) (.here rfl) is).onward ⟨.successor has.counting rfl rfl, rfl⟩
theorem zero_gets : Gets world (word c.zero) (.numeral (0 : Nat)) := ⟨.first has.counting rfl, rfl⟩
/-- A value by a count, at zero. -/
theorem counted_zero {type base step major : Term} (bare : type.frees = [] ∧ base.frees = [] ∧ step.frees = []) (whole : base.loose = 0) (is : Gets world major (.numeral (0 : Nat))) : Gets world (c.counted type base step major) base := by
  obtain ⟨_, _, known⟩ := has.recursor
  obtain ⟨a, b, d⟩ := bare
  have motive : (Term.lambda (word c.number) type).frees = [] := by simp [Term.frees, word, a]
  refine (Gets.apply (.here (by simp [Term.frees, word, a, b, d])) (is.onward ⟨.none has.counting rfl, rfl⟩)).onward ?_
  have fired := Becomes.iota (world := world) (hypotheses := .none) (levels := [.successor .zero]) (others := []) (parameters := []) (fields := []) (before := [.lambda (word c.number) type, base, step]) (place := 0) known rfl rfl rfl rfl
  have bare : ∀ one ∈ [Term.lambda (word c.number) type, base, step], one.frees = [] := by simp [Term.frees, word, a, b, d]
  have given_ := Gets.fed (world := world) (arguments := [.lambda (word c.number) type, base, step]) (f := c.at_zero.given ["motive level"] [.successor .zero]) rfl bare
  have is : fed (c.at_zero.given ["motive level"] [.successor .zero]) [.lambda (word c.number) type, base, step] = base := by
    simp [at_zero, Term.given, fed, Term.placed, Term.applied, Term.placed_same (Nat.le_of_eq whole)]
  rw [is] at given_
  exact .step fired (Gets.applied (world := world) (.here rfl) bare).2 given_
/-- And at the count after another: the step at that count and its own value. -/
theorem counted_next {type base step major : Term} {count : Nat} (bare : type.frees = [] ∧ base.frees = [] ∧ step.frees = []) (whole : type.loose ≤ 1 ∧ base.loose = 0 ∧ step.loose = 0) (is : Gets world major (.numeral (count + 1 : Nat))) :
    Gets world (c.counted type base step major) (.apply (.apply step (.numeral count)) (c.counted type base step (.numeral count))) := by
  obtain ⟨_, _, known⟩ := has.recursor
  obtain ⟨a, b, d⟩ := bare
  obtain ⟨p, q, r⟩ := whole
  have motive : (Term.lambda (word c.number) type).frees = [] := by simp [Term.frees, word, a]
  have motive_whole : (Term.lambda (word c.number) type).loose = 0 := by simp only [Term.loose, word]; omega
  refine (Gets.apply (.here (by simp [Term.frees, word, a, b, d])) (is.onward ⟨.next has.counting (smaller := .numeral count) rfl rfl, rfl⟩)).onward ?_
  have fired := Becomes.iota (world := world) (hypotheses := .none) (levels := [.successor .zero]) (others := []) (parameters := []) (fields := [.numeral count]) (before := [.lambda (word c.number) type, base, step]) (place := 1) known rfl rfl rfl rfl
  have bare : ∀ one ∈ [Term.lambda (word c.number) type, base, step, .numeral count], one.frees = [] := by simp [Term.frees, word, a, b, d]
  have given_ := Gets.fed (world := world) (arguments := [.lambda (word c.number) type, base, step, .numeral count]) (f := c.at_next.given ["motive level"] [.successor .zero]) rfl bare
  have still : ∀ {t v : Term} {depth : Nat}, t.loose = 0 → t.placed [v] depth = t := fun is => Term.placed_same (by omega)
  have is : fed (c.at_next.given ["motive level"] [.successor .zero]) [.lambda (word c.number) type, base, step, .numeral count] = .apply (.apply step (.numeral count)) (c.counted type base step (.numeral count)) := by
    generalize same : Term.lambda (word c.number) type = m at motive_whole
    simp [at_next, Term.given, Level.given, fed, Term.placed, Term.applied, still q, still r, still motive_whole, counted, same]
  rw [is] at given_
  exact .step fired (Gets.applied (world := world) (.here rfl) bare).2 given_
/-- So a value by a count is, at each count, what these say it is. -/
theorem counted_gets {type base step : Term} (bare : type.frees = [] ∧ base.frees = [] ∧ step.frees = []) (whole : type.loose ≤ 1 ∧ base.loose = 0 ∧ step.loose = 0) (value : Nat → Term) (first : Gets world base (value 0)) (after : ∀ count : Nat, Gets world (.apply (.apply step (.numeral count)) (value count)) (value (count + 1))) :
    ∀ (count : Nat) {major : Term}, Gets world major (.numeral count) → Gets world (c.counted type base step major) (value count) := fun count => by
  induction count with
  | zero => exact fun is => (counted_zero has bare whole.2.1 is).onward first
  | succ count ih => exact fun is => (counted_next has bare whole is).onward ((Gets.apply (.here (by simp [Term.frees, bare.2.2])) (ih (.here rfl))).onward (after count))
/-- A function given what it takes is its value given that. -/
theorem called {id : Int} {value : Term} (among : (id, value) ∈ c.values) (closed : value.given [] [] = value ∧ value.frees = []) {arguments : List Term} (bare : ∀ one ∈ arguments, one.frees = []) : Gets world ((word id).applied arguments) (fed value arguments) := by
  obtain ⟨type, known⟩ := has.values _ among
  have delta : Gets world (word id) value := ⟨by have := Becomes.delta (world := world) (hypotheses := .none) (levels := []) known rfl; rw [closed.1] at this; exact this, closed.2⟩
  exact (Gets.applied delta bare).onward (.fed closed.2 bare)
omit has in
theorem numbers_bare {a b : Nat} : ∀ one ∈ [Term.numeral a, .numeral b], one.frees = [] := by simp [Term.frees]
omit has in
theorem one_bare {a : Nat} : ∀ one ∈ [Term.numeral a], one.frees = [] := by simp [Term.frees]
/-- The same with arguments that compute to counts. -/
theorem given_counts {id : Int} {x y v : Term} {a b : Nat} (one : Gets world x (.numeral a)) (other : Gets world y (.numeral b)) (is : Gets world (call id (.numeral a) (.numeral b)) v) : Gets world (call id x y) v := (((Gets.here rfl).apply one).apply other).onward is
omit has in
/-- A step given the count before and the value there. -/
theorem stepped_gets {type body one before v : Term} (bare : (c.stepped type body).frees = []) (each : one.frees = [] ∧ before.frees = []) (rest : Gets world ((body.placed [one] 1).placed [before] 0) v) : Gets world (.apply (.apply (c.stepped type body) one) before) v := by
  have fed_ := Gets.fed (world := world) (arguments := [one, before]) bare (by simp [each])
  have is : fed (c.stepped type body) [one, before] = (body.placed [one] 1).placed [before] 0 := by
    simp only [stepped, fed, Term.placed]
    generalize (body.placed [one] 1).placed [before] 0 = t
    cases t <;> rfl
  rw [is] at fed_; exact fed_.onward rest
local macro "bare%" : term => `(⟨rfl, rfl, rfl⟩)
local macro "shut%" : term => `(⟨Nat.le_of_ble_eq_true rfl, rfl, rfl⟩)
theorem predecessor_gets (n : Nat) : Gets world (.apply (word c.predecessor) (.numeral n)) (.numeral (n - 1 : Nat)) := by
  refine (called has (.head _) ⟨rfl, rfl⟩ one_bare).onward ?_
  exact counted_gets has bare% shut% (fun n => .numeral (n - 1 : Nat)) (zero_gets has) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ (by exact .here rfl)) n (.here rfl)
theorem add_gets (a b : Nat) : Gets world (call c.add (.numeral a) (.numeral b)) (.numeral (a + b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.head _))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact counted_gets has bare% shut% (fun b => .numeral (a + b : Nat)) (.here rfl) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ (by exact next_gets has (.here rfl))) b (.here rfl)
theorem subtract_gets (a b : Nat) : Gets world (call c.subtract (.numeral a) (.numeral b)) (.numeral (a - b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.head _)))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact counted_gets has bare% shut% (fun b => .numeral (a - b : Nat)) (.here rfl) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ (by exact predecessor_gets has _)) b (.here rfl)
theorem multiply_gets (a b : Nat) : Gets world (call c.multiply (.numeral a) (.numeral b)) (.numeral (a * b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact counted_gets has bare% shut% (fun b => .numeral (a * b : Nat)) (zero_gets has) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ (by exact add_gets has _ _)) b (.here rfl)
theorem power_gets (a b : Nat) : Gets world (call c.power (.numeral a) (.numeral b)) (.numeral (a ^ b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact counted_gets has bare% shut% (fun b => .numeral (a ^ b : Nat)) (next_gets has (zero_gets has)) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ (by exact multiply_gets has _ _)) b (.here rfl)

/-! ### By both counts at once -/

omit has in
/-- The function of the second count that such a one is at each first count: this one at zero, and at the count after another `first` at zero and the function before at the counts before. -/
def rows (c : Counts) (type : Int) (at_zero : Term) (first : Nat → Term) : Nat → Term
  | 0 => at_zero
  | count + 1 => c.over (c.counted (word type) (first count) (c.stepped (word type) (.apply (rows c type at_zero first count) (.bound 1))) (.bound 0))
omit has in
theorem rows_closed {type : Int} {at_zero : Term} {first : Nat → Term} (zero : at_zero.frees = [] ∧ at_zero.loose = 0) (each : ∀ n, (first n).frees = [] ∧ (first n).loose = 0) : ∀ n, (c.rows type at_zero first n).frees = [] ∧ (c.rows type at_zero first n).loose = 0
  | 0 => zero
  | n + 1 => by
    have ih := rows_closed (type := type) zero each n
    constructor <;> simp [rows, over, counted, stepped, word, Term.frees, Term.loose, ih, each]
theorem rows_get {type : Int} {at_zero : Term} {first : Nat → Term} (zero : at_zero.frees = [] ∧ at_zero.loose = 0) (each : ∀ n, (first n).frees = [] ∧ (first n).loose = 0) (row : Nat → Nat → Term)
    (start : ∀ j : Nat, Gets world (.apply at_zero (.numeral j)) (row 0 j)) (edge : ∀ i, Gets world (first i) (row (i + 1) 0)) (within : ∀ i j, row (i + 1) (j + 1) = row i j) : ∀ i j : Nat, Gets world (.apply (c.rows type at_zero first i) (.numeral j)) (row i j) := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    intro j
    obtain ⟨bare, whole_⟩ := rows_closed (c := c) (type := type) zero each i
    have still : ∀ {t v : Term} {depth : Nat}, t.loose = 0 → t.placed [v] depth = t := fun is => Term.placed_same (by omega)
    have opened := Gets.fed (world := world) (arguments := [.numeral j]) (rows_closed (c := c) (type := type) zero each (i + 1)).1 one_bare
    have is : fed (c.rows type at_zero first (i + 1)) [.numeral j] = c.counted (word type) (first i) (c.stepped (word type) (.apply (c.rows type at_zero first i) (.bound 1))) (.numeral j) := by
      simp [rows, over, fed, Term.placed, Term.applied, counted, stepped, word, still whole_, still (each i).2]
    rw [is] at opened
    refine opened.onward ?_
    have step_bare : (c.stepped (word type) (.apply (c.rows type at_zero first i) (.bound 1))).frees = [] := by simp [stepped, word, Term.frees, bare]
    refine counted_gets has ⟨rfl, (each i).1, step_bare⟩ ⟨Nat.zero_le _, (each i).2, by simp [stepped, word, Term.loose, whole_]⟩ (row (i + 1)) (edge i) (fun k => ?_) j (.here rfl)
    have fed_ := Gets.fed (world := world) (arguments := [.numeral k, row (i + 1) k]) step_bare
      (fun one among => by
        rcases List.mem_cons.mp among with rfl | among
        · rfl
        · cases List.mem_singleton.mp among
          cases k with
          | zero => exact (edge i).2
          | succ k => rw [within]; exact (ih k).2)
    have is : fed (c.stepped (word type) (.apply (c.rows type at_zero first i) (.bound 1))) [.numeral k, row (i + 1) k] = .apply (c.rows type at_zero first i) (.numeral k) := by
      simp [stepped, fed, Term.placed, Term.applied, word, still whole_]
    rw [is] at fed_
    rw [within]; exact fed_.onward (ih k)
/-- And such a function as it is written is that. -/
theorem paired_gets {type : Int} {at_zero first : Term} {firsts : Nat → Term} (zero : at_zero.frees = [] ∧ at_zero.loose = 0) (each : ∀ n, (firsts n).frees = [] ∧ (firsts n).loose = 0) (bare : first.frees = []) (low : first.loose ≤ 3) (are : ∀ (n : Nat) (before : Term), (first.placed [.numeral n] 2).placed [before] 1 = firsts n) (i : Nat) :
    Gets world (c.paired (word type) at_zero first (.numeral i)) (c.rows type at_zero firsts i) := by
  have closed_ := rows_closed (c := c) (type := type) zero each
  have step_bare : (c.stepped (.pi (word c.number) (word type)) (c.over (c.counted (word type) first (c.stepped (word type) (.apply (.bound 3) (.bound 1))) (.bound 0)))).frees = [] := by simp [stepped, over, counted, word, Term.frees, bare]
  refine counted_gets has ⟨rfl, zero.1, step_bare⟩ ⟨Nat.zero_le _, zero.2, by simp [stepped, over, counted, word, Term.loose]; omega⟩ _ (.here zero.1) (fun k => ?_) i (.here rfl)
  have fed_ := Gets.fed (world := world) (arguments := [.numeral k, c.rows type at_zero firsts k]) step_bare (by simp [Term.frees, (closed_ k).1])
  have is : fed (c.stepped (.pi (word c.number) (word type)) (c.over (c.counted (word type) first (c.stepped (word type) (.apply (.bound 3) (.bound 1))) (.bound 0)))) [.numeral k, c.rows type at_zero firsts k] = c.rows type at_zero firsts (k + 1) := by
    simp [stepped, over, counted, rows, fed, Term.placed, Term.applied, word, are]
  rw [is] at fed_; exact fed_
def told (c : Counts) (is : Prop) [Decidable is] : Term := if is then word c.yes else word c.no
omit has in
theorem told_bare {is : Prop} [Decidable is] : (c.told is).frees = [] := by unfold told; split <;> rfl
theorem compared_gets {test : Term} (closed_ : test.frees = [] ∧ test.loose = 0 ∧ test.given [] [] = test) (row : Nat → Nat → Term) (start : ∀ j : Nat, Gets world (.apply test (.numeral j)) (row 0 j)) (edge : ∀ i, row (i + 1) 0 = word c.no) (within : ∀ i j, row (i + 1) (j + 1) = row i j) (a b : Nat) :
    Gets world (.apply (call c.compared test (.numeral a)) (.numeral b)) (row a b) := by
  have opened := called has (id := c.compared) (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ⟨rfl, rfl⟩ (arguments := [test, .numeral a]) (by simp [closed_.1, Term.frees])
  have is : fed (.lambda (.pi (word c.number) (word c.truth)) (c.over (c.paired (word c.truth) (.bound 1) (word c.no) (.bound 0)))) [test, .numeral a] = c.paired (word c.truth) test (word c.no) (.numeral a) := by
    simp [paired, stepped, over, counted, fed, Term.placed, Term.applied, word, Term.placed_same (Nat.le_of_eq closed_.2.1)]
  rw [is] at opened
  have both := opened.onward (paired_gets has (type := c.truth) (first := word c.no) (firsts := fun _ => word c.no) ⟨closed_.1, closed_.2.1⟩ (fun _ => ⟨rfl, rfl⟩) rfl (Nat.zero_le _) (fun _ _ => rfl) a)
  exact (both.apply (.here rfl)).onward (rows_get has ⟨closed_.1, closed_.2.1⟩ (fun _ => ⟨rfl, rfl⟩) row start (fun i => by rw [edge]; exact .here rfl) within a b)
theorem is_zero_gets (n : Nat) : Gets world (.apply (word c.is_zero) (.numeral n)) (c.told (0 = n)) := by
  refine (called has (value := _) (.tail _ (.head _)) ⟨rfl, rfl⟩ one_bare).onward ?_
  exact counted_gets has bare% shut% (fun n => c.told (0 = n)) (.here rfl) (fun k => stepped_gets rfl ⟨rfl, told_bare⟩ (by exact .here rfl)) n (.here rfl)
theorem equals_gets (a b : Nat) : Gets world (call c.equals (.numeral a) (.numeral b)) (c.told (a = b)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact compared_gets has (test := word c.is_zero) ⟨rfl, rfl, rfl⟩ (fun a b => c.told (a = b)) (is_zero_gets has) (fun i => by simp [told]) (fun i j => by simp [told]) a b
theorem at_most_gets (a b : Nat) : Gets world (call c.at_most (.numeral a) (.numeral b)) (c.told (a ≤ b)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  exact compared_gets has (test := c.over (word c.yes)) ⟨rfl, rfl, rfl⟩ (fun a b => c.told (a ≤ b)) (fun j => (Gets.fed (arguments := [.numeral j]) rfl one_bare).onward (by simp only [told, Nat.zero_le, ↓reduceIte]; exact .here rfl)) (fun i => by simp [told]) (fun i j => by simp [told]) a b
/-- A count chosen by a truth. -/
theorem branched_gets {condition at_yes at_no : Term} {is : Prop} [Decidable is] (bare : at_yes.frees = [] ∧ at_no.frees = []) (whole_ : at_no.loose = 0 ∧ at_yes.loose = 0) (told_ : Gets world condition (c.told is)) : Gets world (c.branched condition at_yes at_no) (if is then at_yes else at_no) := by
  obtain ⟨_, _, known⟩ := has.split
  obtain ⟨a, b⟩ := bare
  have still : ∀ {t v : Term} {depth : Nat}, t.loose = 0 → t.placed [v] depth = t := fun is => Term.placed_same (by omega)
  have each : ∀ one ∈ [Term.lambda (word c.truth) (word c.number), at_no, at_yes], one.frees = [] := by simp [Term.frees, word, a, b]
  refine (Gets.apply (.here (by simp [Term.frees, word, a, b])) told_).onward ?_
  unfold told
  split
  · have fired := Becomes.iota (world := world) (hypotheses := .none) (levels := [.successor .zero]) (others := []) (parameters := []) (fields := []) (before := [.lambda (word c.truth) (word c.number), at_no, at_yes]) (place := 1) known rfl rfl rfl rfl
    have given_ := Gets.fed (world := world) (arguments := [.lambda (word c.truth) (word c.number), at_no, at_yes]) (f := (c.at_truth 1).given ["motive level"] [.successor .zero]) rfl each
    have is : fed ((c.at_truth 1).given ["motive level"] [.successor .zero]) [.lambda (word c.truth) (word c.number), at_no, at_yes] = at_yes := by simp [at_truth, Term.given, fed, Term.placed, Term.applied]
    rw [is] at given_
    exact .step fired (Gets.applied (world := world) (.here rfl) each).2 given_
  · have fired := Becomes.iota (world := world) (hypotheses := .none) (levels := [.successor .zero]) (others := []) (parameters := []) (fields := []) (before := [.lambda (word c.truth) (word c.number), at_no, at_yes]) (place := 0) known rfl rfl rfl rfl
    have given_ := Gets.fed (world := world) (arguments := [.lambda (word c.truth) (word c.number), at_no, at_yes]) (f := (c.at_truth 0).given ["motive level"] [.successor .zero]) rfl each
    have is : fed ((c.at_truth 0).given ["motive level"] [.successor .zero]) [.lambda (word c.truth) (word c.number), at_no, at_yes] = at_no := by simp [at_truth, Term.given, fed, Term.placed, Term.applied, still whole_.1]
    rw [is] at given_
    exact .step fired (Gets.applied (world := world) (.here rfl) each).2 given_
omit has in
/-- What a count and the next leave over, and how often they hold another. -/
theorem divided_next (k b : Nat) : (k + 1) % b = (if k % b + 1 = b then 0 else k % b + 1) ∧ (k + 1) / b = (if k % b + 1 = b then k / b + 1 else k / b) := by
  rcases Nat.eq_zero_or_pos b with rfl | some_
  · simp
  have whole_ : k + 1 = k % b + 1 + b * (k / b) := by have := Nat.mod_add_div k b; omega
  have low := Nat.mod_lt k some_
  split
  · next is =>
    have : k + 1 = b * (k / b + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this]; exact ⟨Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ some_⟩
  · next is =>
    have less : k % b + 1 < b := by omega
    refine ⟨?_, ?_⟩
    · conv => lhs; rw [whole_]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt less]
    · conv => lhs; rw [whole_]
      rw [Nat.add_mul_div_left _ _ some_, Nat.div_eq_of_lt less, Nat.zero_add]
theorem remainder_gets (a b : Nat) : Gets world (call c.remainder (.numeral a) (.numeral b)) (.numeral (a % b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  refine counted_gets has bare% shut% (fun a => .numeral (a % b : Nat)) (by rw [Nat.zero_mod]; exact zero_gets has) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ ?_) a (.here rfl)
  refine (branched_gets has (is := k % b + 1 = b) (at_yes := word c.zero) (at_no := c.next (.numeral (k % b : Nat))) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (given_counts has (next_gets has (.here rfl)) (.here rfl) (equals_gets has _ _))).onward ?_
  rw [(divided_next k b).1]
  split
  · exact zero_gets has
  · exact next_gets has (.here rfl)
theorem divide_gets (a b : Nat) : Gets world (call c.divide (.numeral a) (.numeral b)) (.numeral (a / b : Nat)) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  refine counted_gets has bare% shut% (fun a => .numeral (a / b : Nat)) (by rw [Nat.zero_div]; exact zero_gets has) (fun k => stepped_gets rfl ⟨rfl, rfl⟩ ?_) a (.here rfl)
  refine (branched_gets has (is := k % b + 1 = b) (at_yes := c.next (.numeral (k / b : Nat))) (at_no := .numeral (k / b : Nat)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (given_counts has (next_gets has (remainder_gets has _ _)) (.here rfl) (equals_gets has _ _))).onward ?_
  rw [(divided_next k b).2]
  split
  · exact next_gets has (.here rfl)
  · exact .here rfl
/-- The difference of two counts as an int: a count, or the one before how far it lies below zero. -/
def apart (c : Counts) (a b : Nat) : Term := if b ≤ a then .apply (word c.natural) (.numeral (a - b : Nat)) else .apply (word c.negative) (.numeral (b - a - 1 : Nat))
theorem difference_gets (a b : Nat) : Gets world (call c.difference (.numeral a) (.numeral b)) (c.apart a b) := by
  refine (called has (value := _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) ⟨rfl, rfl⟩ numbers_bare).onward ?_
  have shut : c.from_zero.frees = [] ∧ c.from_zero.loose = 0 := ⟨rfl, rfl⟩
  have each : ∀ n : Nat, (Term.apply (word c.natural) (c.next (.numeral n))).frees = [] ∧ (Term.apply (word c.natural) (c.next (.numeral n))).loose = 0 := fun _ => ⟨rfl, rfl⟩
  refine ((paired_gets has (type := c.int) (first := .apply (word c.natural) (c.next (.bound 2))) shut each rfl (Nat.le_of_ble_eq_true rfl) (fun _ _ => rfl) a).apply (.here rfl)).onward ?_
  refine rows_get has shut each c.apart (fun j => ?_) (fun i => ?_) (fun i j => ?_) a b
  · refine (Gets.fed (arguments := [.numeral j]) rfl one_bare).onward ?_
    refine counted_gets has bare% shut% (c.apart 0) ((Gets.here rfl).apply (zero_gets has)) (fun k => stepped_gets rfl ⟨rfl, by unfold apart; split <;> rfl⟩ (.here rfl)) j (.here rfl)
  · exact (Gets.here rfl).apply (next_gets has (.here rfl))
  · simp only [apart, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
omit has in
/-- Where the functions computed at once are these, each with its value, computing them at once adds nothing. -/
theorem In.computed {world : World} {c : Counts} (has : c.In world.unbound) (signs : world.signs = some (word c.natural, word c.negative)) (only : ∀ id kind, world.shortcut id kind →
    (kind, id) ∈ [(.add, c.add), (.subtract, c.subtract), (.multiply, c.multiply), (.power, c.power), (.equal, c.equals), (.atMost, c.at_most), (.remainder, c.remainder), (.divide, c.divide), (.difference, c.difference)]) {inside : Int → Option Term} : world.Computed inside := fun id kind counting known counts => by
  have among := only id kind known
  cases (show world.counting = some c.counting from has.counting).symm.trans counts
  have valued : ∃ value, (id, value) ∈ c.values := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
    rcases among with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, by unfold Counts.values; repeat (first | exact .head _ | apply List.Mem.tail)⟩
  obtain ⟨value, among_⟩ := valued
  obtain ⟨type, declared⟩ := has.values _ among_
  refine ⟨_, declared, rfl, fun a b result gives => ?_⟩
  have has := has.opened (inside := inside)
  suffices Gets (world.unbound.opened inside) (Counts.call id (.numeral a) (.numeral b)) result from this.1
  rw [signs] at gives
  cases gives with
  | sum is => simp at among; subst among; exact (add_gets has a b).onward (literal has is)
  | difference is => simp at among; subst among; exact (subtract_gets has a b).onward (literal has is)
  | product is => simp at among; subst among; exact (multiply_gets has a b).onward (literal has is)
  | power is => simp at among; subst among; exact (power_gets has a b).onward (literal has is)
  | quotient is => simp at among; subst among; exact (divide_gets has a b).onward (literal has is)
  | rest is => simp at among; subst among; exact (remainder_gets has a b).onward (literal has is)
  | same is => simp at among; subst among; have := equals_gets has a b; rwa [told, ite_eq_left is] at this
  | unlike is => simp at among; subst among; have := equals_gets has a b; rwa [told, ite_eq_right is] at this
  | within is => simp at among; subst among; have := at_most_gets has a b; rwa [told, ite_eq_left is] at this
  | above is => simp at among; subst among; have := at_most_gets has a b; rwa [told, ite_eq_right (Nat.not_le.mpr is)] at this
  | whole signs is count => simp at among; subst among; cases signs; have := difference_gets has a b; rw [apart, ite_eq_left is] at this; exact this.onward ((Gets.here rfl).apply (literal has count))
  | below signs is count => simp at among; subst among; cases signs; have := difference_gets has a b; rw [apart, ite_eq_right (Nat.not_le.mpr is)] at this; exact this.onward ((Gets.here rfl).apply (literal has count))
#print axioms In.computed
end Counts
end Language.Kernel
