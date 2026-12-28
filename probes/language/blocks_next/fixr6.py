from pathlib import Path
K = Path(__file__).parent / "knot"
def edit(name, *pairs):
    file = K / f"{name}.lean"; text = file.read_text()
    for old, new, count in pairs:
        assert text.count(old) == count, (name, old, text.count(old)); text = text.replace(old, new)
    file.write_text(text)
edit("enlarged",
 ("  fits : ∀ type ∈ plain, Fit world types 0 type.type ∧ ∀ case ∈ type.cases, Fit world types 0 case\n", "  fits : ∀ type ∈ plain, Fit world types 0 type.type ∧ ∀ case ∈ type.cases, Fit world types 0 case\n  apart : nesting.keys.Nodup\n", 1),
 ("  fits := fun type among => (h.fits type among).imp since.fits fun cases case among => since.fits (cases case among)\n", "  fits := fun type among => (h.fits type among).imp since.fits fun cases case among => since.fits (cases case among)\n  apart := h.apart\n", 1),
 ("fun type' among => ?_⟩\n  · rcases List.mem_append.mp among with among | among\n    · exact (later.contains", "fun type' among => ?_, ?_⟩\n  · rcases List.mem_append.mp among with among | among\n    · exact (later.contains", 1),
 ("fun case among => since.fits (cases case among)⟩\nrests_on", """fun case among => since.fits (cases case among)⟩
  · have typed : ∀ other ∈ nesting.keys, ∃ type, typedBy types other = some type := fun other among => by
      rcases List.mem_append.mp among with among | among
      · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        obtain ⟨type, -, is⟩ := h.headers place other at_; exact ⟨_, is⟩
      · obtain ⟨one, among, rfl⟩ := List.mem_map.mp among
        obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among
        exact ⟨_, (h.copies place _ _ (List.getElem?_eq_getElem low) (List.getElem?_eq_getElem (by rw [h.count]; exact low))).1⟩
    simp only [Nesting.keys, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
    refine List.nodup_append.mpr ⟨h.apart, by simp, fun a in_ b in' is => ?_⟩
    obtain rfl : b = key := by simpa using in'
    obtain ⟨type, known⟩ := typed a in_
    rw [is, fresh] at known; cases known
rests_on""", 1))
edit("restating", ("  fits := fun type among => (h.fits type among).imp (Fit.still more) fun cases case among => (cases case among).still more\n", "  fits := fun type among => (h.fits type among).imp (Fit.still more) fun cases case among => (cases case among).still more\n  apart := h.apart\n", 1))
edit("unwinding", ("  contains := h.contains\n", "  contains := h.contains\n  apart := h.apart\n", 1))
edit("parametered",
 ("""  onward Beside.ranked (depth := depth) (state := State.mk _ _ _ _) (by exact h) (less.under (by omega)) (by exact shares) (by exact hx) fits
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, rank, rfl, ranks⟩
  straight []
""", "  have since1 := Since.here h.stands\n", 1),
 ("theorem parameters_entered_goes (depth : Nat) (less : Below world depth)", "theorem parameters_entered_goes (depth : Nat)", 1),
 (" (shares : state.globals = s.shared)\n    (writes : Writes ((s.by held).seen state.objects) block w) (fits", "\n    (writes : Writes ((s.by held).seen state.objects) block w) (fits", 1),
 ("h1.more", "h.more", 1), ("objects1", "state.objects", 9), ("types1", "types", 3))
