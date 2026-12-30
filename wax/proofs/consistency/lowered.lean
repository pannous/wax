/- Types that are well said in a larger environment are so in a smaller one, where what they say is built of what that types. -/
import own_types
import normal_forms
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n m : Nat} {E : Env ζ} {E' : Env ζ'}
theorem Built.renamed {e : Expr ζ ℓ n} (built : Built E e) : ∀ {m : Nat} (ρ : Ren n m), Built E (e.rename ρ) := by
  induction built with
  | var i => exact fun ρ => .var _
  | sort u => exact fun ρ => .sort u
  | app _ _ ih jh => exact fun ρ => .app (ih ρ) (jh ρ)
  | lam _ _ ih jh => exact fun ρ => .lam (ih ρ) (jh _)
  | function _ _ ih jh => exact fun ρ => .function (ih ρ) (jh _)
  | let_ _ _ _ ih jh kh => exact fun ρ => .let_ (ih ρ) (jh ρ) (kh _)
  | field place _ ih => exact fun ρ => .field place (ih ρ)
  | closed typed => intro m ρ; rw [← Expr.subst_vars, Expr.wkClosed_subst]; exact .closed typed
/-- What is so built is built so still where such are put in. -/
theorem Built.put {e : Expr ζ ℓ n} (built : Built E e) : ∀ {m : Nat} {σ : Subst ζ ℓ n m}, (∀ i, Built E (σ i)) → Built E (e.subst σ) := by
  have lift {n m : Nat} {σ : Subst ζ ℓ n m} (each : ∀ i, Built E (σ i)) : ∀ i, Built E (σ.lift i) := fun i => by
    induction i using Fin.lastCases with
    | last => rw [Subst.lift_last]; exact .var _
    | cast i => rw [Subst.lift_castSucc]; exact (each i).renamed _
  induction built with
  | var i => exact fun each => each i
  | sort u => exact fun _ => .sort u
  | app _ _ ih jh => exact fun each => .app (ih each) (jh each)
  | lam _ _ ih jh => exact fun each => .lam (ih each) (jh (lift each))
  | function _ _ ih jh => exact fun each => .function (ih each) (jh (lift each))
  | let_ _ _ _ ih jh kh => exact fun each => .let_ (ih each) (jh each) (kh (lift each))
  | field place _ ih => exact fun each => .field place (ih each)
  | closed typed => intro m σ _; rw [Expr.wkClosed_subst]; exact .closed typed
/-- What stands in a context is so built. -/
def BuiltIn (E : Env ζ) {k : Nat} (Δ : Ctx ζ ℓ n k) : Prop := Δ.Forall fun _ A => Built E A
theorem BuiltIn.get {Γ : Ctx ζ ℓ 0 n} (built : BuiltIn E Γ) (v : Var n) : Built E (Γ.get v) := by
  induction built with
  | nil => exact v.elim0
  | snoc _ last ih =>
    rw [Ctx.get]; split
    · exact last.renamed _
    · exact (ih _).renamed _
theorem BuiltIn.append {k l : Nat} {Γ : Ctx ζ ℓ n k} {Δ : Ctx ζ ℓ k l} (one : BuiltIn E Γ) (other : BuiltIn E Δ) : BuiltIn E (Γ ++ Δ) := by
  induction other with
  | nil => exact one
  | snoc _ last ih => exact .snoc ih last
theorem BuiltIn.ofEntries : ∀ {k : Nat} {types : (i : Fin k) → Expr ζ ℓ (n + i.val)}, (∀ i, Built E (types i)) → BuiltIn E (Ctx.ofEntries types)
  | 0, _, _ => .nil
  | _ + 1, _, each => .snoc (BuiltIn.ofEntries fun i => each i.castSucc) (each (Fin.last _))
section
variable (pre : Env.Prefix E E') (sane : E ⊢ ok) (sane' : E' ⊢ ok) {Γ : Ctx ζ ℓ 0 n} {e A : Expr ζ ℓ n}
include pre sane sane'
theorem Built.sorted (built : Built E e) (good : E[Γ] ⊢ ok) {u : Metalean.Level ℓ} (typed : E'[Γ.map pre.sigs] ⊢ e.map pre.sigs : .sort u) : E[Γ] ⊢ e : .sort u := by
  have := (built.lowers (pre := pre) sane sane' (τ := Subst.id) (Γ := Γ) good fun i => ⟨_, good.var i⟩).check (A := .sort u) sane sane' good ⟨_, .sortDF⟩ (by rw [Expr.subst_id]; exact typed)
  rwa [Expr.subst_id] at this
/-- A typing of the larger environment is one of the smaller. -/
theorem Built.typed (built : Built E e) (type : Built E A) (good : E[Γ] ⊢ ok) (typed : E'[Γ.map pre.sigs] ⊢ e.map pre.sigs : A.map pre.sigs) : E[Γ] ⊢ e : A := by
  obtain ⟨_, lies⟩ := typed.regular
  have := (built.lowers (pre := pre) sane sane' (τ := Subst.id) (Γ := Γ) good fun i => ⟨_, good.var i⟩).check sane sane' good ⟨_, type.sorted pre sane sane' good lies⟩ (by rw [Expr.subst_id]; exact typed)
  rwa [Expr.subst_id] at this
theorem BuiltIn.context {Γ : Ctx ζ ℓ 0 n} (built : BuiltIn E Γ) (good : E'[Γ.map pre.sigs] ⊢ ok) : E[Γ] ⊢ ok := by
  induction built with
  | nil => exact .nil
  | snoc _ last ih =>
    have .snoc good ⟨_, typed⟩ := good
    have good := ih good
    exact good.snoc ⟨_, last.sorted pre sane sane' good typed⟩
theorem BuiltIn.telescope {k : Nat} {Δ : Ctx ζ ℓ n k} (built : BuiltIn E Δ) (good : E[Γ] ⊢ ok) (whole : E'[Γ.map pre.sigs] ⊢ (Δ.map pre.sigs) ctx) : E[Γ] ⊢ Δ ctx := by
  induction built with
  | nil => exact .nil
  | snoc before last ih =>
    have .snoc whole ⟨u, _, typed⟩ := whole
    have whole := ih whole
    exact .snoc whole ⟨u, trivial, last.sorted pre sane sane' (whole.appendCtxWF good) (by rw [Ctx.map_append]; exact typed)⟩
theorem Built.fits {k : Nat} {Δ : Ctx ζ ℓ 0 k} (types : BuiltIn E Δ) {σ : Subst ζ ℓ k n} (each : ∀ v, Built E (σ v)) (good : E[Γ] ⊢ ok) (fit : E'[Γ.map pre.sigs] ⊢ (fun v => (σ v).map pre.sigs) ⊣ Δ.map pre.sigs) : E[Γ] ⊢ σ ⊣ Δ := fun v =>
  (each v).typed pre sane sane' ((types.get v).put each) good (by
    have := fit v
    rw [Ctx.get_map] at this
    rw [Expr.map_subst]; exact this)
end

/-! ### Of types declared together -/

namespace Branching.Text
variable {t : Branching}
/-- All that a text says is so built. -/
structure Built (E : Env ζ) (text : t.Text ζ) : Prop where
  params : BuiltIn E text.params
  indices : ∀ s, BuiltIn E (text.indices s)
  field : ∀ case place, Kernel.Built E (text.field case place)
  arm : ∀ case own place, Kernel.Built E (text.arm case own place)
  aim : ∀ case own i, Kernel.Built E (text.aim case own i)
  target : ∀ case i, Kernel.Built E (text.target case i)
/-- So types that are well said in a larger environment are in a smaller one that types what they are built of. -/
theorem Right.lowers (pre : Env.Prefix E E') (sane : E ⊢ ok) (sane' : E' ⊢ ok) {text : t.Text ζ} (built : text.Built E) (right : (text.map pre.sigs).Right E') : text.Right E := by
  have fields_ : ∀ case count low, BuiltIn E (text.params ++ text.fields case count low) := fun case count low => built.params.append (.ofEntries fun place => built.field case _)
  have reach_ : ∀ case own count low, BuiltIn E (text.reach case own count low) := fun case own count low => .ofEntries fun place => built.arm case own _
  have all_ : ∀ s, BuiltIn E (text.all s) := fun s => built.params.append (built.indices s)
  have all_is : ∀ s, (text.map pre.sigs).all s = (text.all s).map pre.sigs := fun s => by simp [Text.all, Text.map]
  have fields_is : ∀ case count low, (text.map pre.sigs).params ++ (text.map pre.sigs).fields case count low = (text.params ++ text.fields case count low).map pre.sigs := fun case count low => by simp [Text.map, Text.fields]
  have reach_is : ∀ case own count low, (text.map pre.sigs).reach case own count low = (text.reach case own count low).map pre.sigs := fun case own count low => by simp [Text.map, Text.reach]
  have row : ∀ {a b n : Nat} {σ : Subst ζ t.levels a n} {τ : Subst ζ t.levels b n}, (fun v => (Fin.append σ τ v).map pre.sigs) = Fin.append (fun v => (σ v).map pre.sigs) fun v => (τ v).map pre.sigs := funext fun v => by induction v using Fin.addCases <;> simp
  have good : ∀ case count low, E[text.params ++ text.fields case count low] ⊢ ok := fun case count low => (fields_ case count low).context pre sane sane' (by
    rw [← fields_is]; exact fields_right right.params (right.field case) count low)
  have good' : ∀ case own count low, E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own count low] ⊢ ok := fun case own count low => ((fields_ case _ _).append (reach_ case own count low)).context pre sane sane' (by
    rw [Ctx.map_append, ← fields_is, ← reach_is]
    exact (reach_right (right.arms case own) count low).appendCtxWF (fields_right right.params (right.field case) _ _))
  exact {
    params := built.params.context pre sane sane' right.params
    indices := fun s => (built.indices s).telescope pre sane sane' (built.params.context pre sane sane' right.params) (right.indices s)
    field := fun case place => (built.field case place).sorted pre sane sane' (good case _ _) (by rw [← fields_is]; exact right.field case place)
    arms := fun case own place => (built.arm case own place).sorted pre sane sane' (good' case own _ _) (by rw [Ctx.map_append, ← fields_is, ← reach_is]; exact right.arms case own place)
    aims := fun case own => Kernel.Built.fits pre sane sane' (all_ _) (fun v => by
        induction v using Fin.addCases with
        | left p => rw [Fin.append_left]; exact .var _
        | right i => rw [Fin.append_right]; exact built.aim case own i) (good' case own _ _) (by
      rw [row, Ctx.map_append, ← fields_is, ← reach_is, ← all_is]; exact right.aims case own)
    targets := fun case => Kernel.Built.fits pre sane sane' (all_ _) (fun v => by
        induction v using Fin.addCases with
        | left p => rw [Fin.append_left]; exact .var _
        | right i => rw [Fin.append_right]; exact built.target case i) (good case _ _) (by
      rw [row, ← fields_is, ← all_is]; exact right.targets case)
    below := right.below
    arms_below := right.arms_below
    above := right.above }
#print axioms Right.lowers
end Branching.Text
end Language.Kernel
