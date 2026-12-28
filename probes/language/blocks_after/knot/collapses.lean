import rules
namespace Language.Kernel
def false_ : Term := .pi (.sort .zero) (.bound 0)
def fact : Term := .pi (.sort .zero) (.pi (.bound 0) (.bound 1))
def proof_ : Term := .lambda (.sort .zero) (.lambda (.bound 0) (.bound 0))
variable (world : World)
theorem sorted {h : Hypotheses} : Equal world h (.sort l) (.sort l) := .here _
theorem fact_typed {h : Hypotheses} : Typed world h fact (.sort (.imax (.successor .zero) (.imax .zero .zero))) := by
  refine .pi (key := 7) (.sort) (.here _) ⟨by simp [Term.frees], by simp [Term.frees], by simp [Term.frees]⟩ ?_ (.here _) (fun _ => rfl)
  refine .pi (key := 8) (.free rfl) (.here _) ⟨by simp [Term.frees, Term.placed], by simp [Term.frees, Term.placed], ?_⟩ (.free rfl) (.here _) (fun _ => rfl)
  simp [Term.frees, Term.placed, Hypotheses.with]
theorem fact_is {h : Hypotheses} : Proposition world h fact := .is (fact_typed world) (.here _) (fun _ => by simp [Level.value])
theorem proof_typed {h : Hypotheses} : Typed world h proof_ fact := by
  refine .lambda (key := 7) (type := .pi (.free 7) (.free 7)) .sort (.here _) ⟨by simp [Term.frees], by simp [Term.frees], by simp [Term.frees]⟩ ?_
  exact .lambda (key := 8) (type := .free 7) (.free rfl) (.here _) ⟨by simp [Term.frees, Term.placed], by simp [Term.frees, Term.placed], by simp [Term.frees, Term.placed]⟩ (.free rfl)
theorem steps : Equal world (fun _ => Option.none) (.lambda fact (.bound 0)) (.lambda fact proof_) := by
  refine .lambda (key := 7) (.here _) ⟨by simp [Term.frees, fact], by simp [Term.frees, proof_], by simp [Term.frees, proof_]⟩ ?_
  exact .proofs (fact_is world) (.free rfl) (proof_typed world) (.here _)
/-- every closed term equals the one proof -/
theorem collapse {any : Term} (closed : any.frees = []) : Equal world (fun _ => Option.none) any proof_ := by
  have one : Equal world (fun _ => Option.none) (.apply (.lambda fact (.bound 0)) any) any := .beta
  have two : Equal world (fun _ => Option.none) (.apply (.lambda fact proof_) any) proof_ := .beta
  exact .past (by simp [Term.frees, fact, closed]) one.turned (.past (by simp [Term.frees, fact, closed, proof_]) (.apply (steps world) (.here _)) two)
theorem inconsistent : Typed world (fun _ => Option.none) (.apply (.lambda false_ (.bound 0)) proof_) false_ := by
  have f : Typed world (fun _ => Option.none) (.lambda false_ (.bound 0)) (.pi false_ false_) := by
    refine .lambda (key := 7) (type := false_) (sort := .sort (.imax (.successor .zero) .zero)) ?_ (.here _) ⟨by simp [Term.frees, false_], by simp [Term.frees], by simp [Term.frees]⟩ (.free rfl)
    exact .pi (key := 8) .sort (.here _) ⟨by simp [Term.frees], by simp [Term.frees], by simp [Term.frees]⟩ (.free rfl) (.here _) (fun _ => rfl)
  refine .apply (body := false_) f (.here _) (fun _ is => .named is) (proof_typed world) ?_
  exact .past (by simp [Term.frees, proof_]) (collapse world (by simp [Term.frees, fact])) (collapse world (by simp [Term.frees, false_])).turned
#print axioms inconsistent
end Language.Kernel
