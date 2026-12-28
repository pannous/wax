/- What an environment knows of its lists while declarations are noted in it. -/
import depending
import dependence_notes
namespace Language.Kernel
open Language.Forms

/-- One id noted in these lists, with a dependence that is told of. -/
abbrev Roll.noted (r : Roll) (now : Rests) (id : Int) (says : Dependence → Prop) : Roll := r.keeping fun after => ∃ one, says one ∧ now.Noted id one after
/-- These declarations noted one after the other, in lists of which what is known before is known. -/
abbrev Roll.noting {α : Type} (r : Roll) (says : α → Dependence → Prop) (added : List (Int × α)) : Roll := r.keeping fun now => ∃ kept, r.keeps kept ∧ kept.Notes says added now
variable {α : Type} {says : α → Dependence → Prop} {world : World} {r : Roll} {state after : State}
theorem Goes.unnoted (h : Goes world r state after) : Goes world (r.noting says []) state after := h.known fun kept known => ⟨kept, known, .none⟩
/-- One more is noted. -/
theorem Goes.another {added : List (Int × α)} {now : Rests} {id : Int} {what : α} (known : ∃ kept, r.keeps kept ∧ kept.Notes says added now) (h : Goes world (r.noted now id (says what)) state after) : Goes world (r.noting says (added ++ [(id, what)])) state after :=
  let ⟨kept, before, notes⟩ := known
  h.known fun _ ⟨_, told, noted⟩ => ⟨kept, before, notes.next told noted⟩
/-- One alone. -/
theorem Goes.alone {now : Rests} {id : Int} {what : α} (known : r.keeps now) (h : Goes world (r.noted now id (says what)) state after) : Goes world (r.noting says [(id, what)]) state after := h.another ⟨now, known, .none⟩
end Language.Kernel
