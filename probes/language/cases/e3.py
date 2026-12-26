from edit import edits
edits('standing.lean',
("theorem lookup_grows {slots : Slots} {name : String}","theorem lookup_grows {slots : Slots} {key name : Key}"),
("(h : Good heap pins size slots state s locals) (free : slots.free place key)","{key : String} (h : Good heap pins size slots state s locals) (free : slots.free place key)"),
("    · show List.lookup name (Language.Forms.replaced key value state.locals) = some old\n      rw [Language.Forms.replaced, List.lookup_cons, other]\n      exact lookup_filtered other read\n    · have : name = key := free","""    · cases name with
      | asked depth => exact read
      | own name =>
        have other : (name == key) = false := by simpa using fun same => is (by rw [same])
        show List.lookup name (Language.Forms.replaced key value state.locals) = some old
        rw [Language.Forms.replaced, List.lookup_cons, other]
        exact lookup_filtered other read
    · have : name = .own key := free"""),
("exact ⟨value, v, by simp [Language.Forms.replaced], at_same","exact ⟨value, v, by simp [Pins.known, Language.Forms.replaced], at_same"),
("theorem StandAll.later (h","""/-- While a function's arguments are computed the function waits in a local. -/
def Pins.asking (pins : Pins) (depth : Nat) (function : Value) : Pins := fun other => if other = depth then some function else pins other
theorem Good.asking {state : State} (h : Good heap pins size slots state s locals) (unused : slots.unused place) (inside : place.toNat < size) (stands : Stands heap s type function [v]) :
    Good heap (pins.asking depth function) size ((.asked depth, place, type) :: slots) state s (locals.set! place.toNat (some v)) := by
  refine ⟨by rw [size_set]; exact h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  rw [List.lookup_cons] at known
  split at known
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    cases known
    exact ⟨function, v, by simp [Pins.known, Pins.asking], at_same (by rw [h.size_is]; exact inside), stands⟩
  · next is =>
    obtain ⟨old, w, read, there, good⟩ := h.holds name at_place at_type known
    refine ⟨old, w, ?_, at_other (unused _ (lookup_mem known)) there, good⟩
    cases name with
    | own => exact read
    | asked other =>
      have : other ≠ depth := fun same => by simp [same] at is
      simpa [Pins.known, Pins.asking, this] using read
/-- Then it is waited for no more. -/
theorem Good.asked {state : State} (h : Good heap (pins.asking depth function) size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry)
    (fresh : slots.lookup (.asked depth) = none) : Good heap pins size slots state s locals := by
  refine ⟨h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  obtain ⟨old, w, read, more⟩ := h.holds name at_place at_type (grows known)
  refine ⟨old, w, ?_, more⟩
  cases name with
  | own => exact read
  | asked other =>
    have : other ≠ depth := fun same => by rw [same, fresh] at known; cases known
    simpa [Pins.known, Pins.asking, this] using read

theorem StandAll.later (h"""),
)
