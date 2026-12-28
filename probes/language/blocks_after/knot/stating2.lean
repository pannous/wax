/- The rule for a constant: its declared type at the levels it is given. -/
import concluding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

theorem constant_rule_comes (whole : world.Whole) (depth : Nat) {id : Int} {levels : List Level} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.constant id levels) x) :
    Calls (checking depth) (key% "constant_rule (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world (.constant id levels))) := by
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  refine Calls.right (function := function% "constant_rule (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fields, Site.fields, List.lookup]
  onward declaration_of_is depth _ (by exact hide_sees) h.tells hx
  rintro _ _ ⟨rfl, declared, known, address, name, own, type, kind, rfl, there, listed, typed, -⟩
  rcases named : s.named with _ | ⟨map, places⟩
  · straight [fields, Site.fields, List.lookup, named]
    exact 5
  · straight [fields, Site.fields, List.lookup, named]
    exact 5
end Language.Kernel
