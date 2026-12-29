/- What lets a block in lets the types without parameters in as links.lean states them: they are taken apart no further than their cases allow.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import links
import levels_still
namespace Language.Kernel
variable {world : World} {links : Links} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}

/-- Such a type as it is written: its header, and its cases over it. -/
def Links.written (links : Links) : WrittenBlock := ⟨0, [⟨.sort links.level, links.cases.map fun case => .pi (.sort links.level) (if case.2 then .pi (.bound 0) (.bound 1) else .bound 0)⟩]⟩
/-- A field that is a value of the type is found to be one. -/
theorem Frame.Positive.holding {hypotheses : Hypotheses} (zeroed : world.Zeroed) {key : Int} {level : Level} (among : key ∈ frame.types) (lies : hypotheses key = some (.sort level)) {field : Term} {holds : Bool} (positive : frame.Positive world hypotheses field holds) (is : field = .free key) : holds = true := by
  cases positive with
  | without becomes without => rw [becomes.variable_still zeroed lies is] at without; exact absurd (List.mem_singleton_self _) (without key among)
  | is => rfl
  | function becomes => cases becomes.variable_still zeroed lies is
/-- What is found of such a type: the level of the block is its own, it has as many cases, and each that holds a value of it is found to hold one field, which is such a value. -/
theorem LicensedBlock.links_found (zeroed : world.Zeroed) (licensed : LicensedBlock world links.written frame found taken) : links.level.Same frame.level ∧ ∃ cases, found[0]? = some cases ∧ cases.length = links.cases.length ∧
    ∀ (at_ : Nat) id facts, links.cases[at_]? = some (id, true) → cases[at_]? = some facts → facts.fields = 1 ∧ facts.recursive ≠ [] := by
  obtain ⟨hypotheses, entered, _, _, _, long, known, _, _, parameters, count, _, each⟩ := licensed.right
  obtain ⟨key, types⟩ : ∃ key, frame.types = [key] := List.length_eq_one_iff.mp long
  have none_ : frame.parameters = [] := by rw [parameters, List.length_eq_zero_iff.mp (show entered.length = 0 from count)]; rfl
  have lies : hypotheses key = some (.sort links.level) := known 0 key _ (by rw [types]; rfl) rfl
  obtain ⟨⟨_, _, header⟩, cases, found_, all, cased⟩ := each 0 _ rfl
  refine ⟨?_, cases, found_, by simpa using all, fun at_ id facts case_is facts_is => ?_⟩
  · obtain ⟨_, _, _, _, takes, opens, _, becomes, same⟩ := header.ends
    rw [none_] at takes
    cases takes; cases opens
    cases becomes.sort_still zeroed rfl; exact same
  · have case := cased at_ _ facts (by rw [List.getElem?_map, case_is]; rfl) facts_is
    have written : links.written.given (.pi (.sort links.level) (.pi (.bound 0) (.bound 1))) (frame.types.map .free) = .pi (.free key) (.free key) := by rw [types]; rfl
    simp only [↓reduceIte] at case
    rw [written] at case
    have fields : facts.fields = 1 := by have := case.counts.1; rw [none_] at this; simpa [Term.spans] using this.symm
    obtain ⟨_, _, _, _, _, takes, opens, _, count, _, _, fields_⟩ := case.ends
    rw [none_] at takes
    cases takes
    cases opens with
    | rest => rw [fields] at count; cases count
    | binder =>
      obtain ⟨_, _, _, positive, _⟩ := fields_ 0 _ _ rfl
      refine ⟨fields, fun empty => ?_⟩
      have := positive.holding zeroed (by rw [types]; exact List.mem_singleton_self _) lies rfl
      simp [empty] at this
/-- So what the rules ask of how far a block is taken apart is what `Links.Right` asks, but for a type whose one case holds a value of it: that has none. -/
theorem LicensedBlock.links_right (zeroed : world.Zeroed) (licensed : LicensedBlock world links.written frame found taken) (far : taken = ⟨links.anywhere, links.plain, links.k⟩) (distinct : links.names.Nodup) (apart : links.ids.Nodup) (own : ∀ name ∈ links.level.parameters, name ∈ links.names) (single : ∀ id, links.cases ≠ [(id, true)]) : links.Right := by
  obtain ⟨level, cases, found_, all, holds⟩ := licensed.links_found zeroed
  subst far
  have one {facts : CaseFound} (is : found = [[facts]]) : ∃ id, links.cases = [(id, false)] := by
    subst is; cases found_
    obtain ⟨⟨id, value⟩, is⟩ := List.length_eq_one_iff.mp all.symm
    cases value with
    | false => exact ⟨id, is⟩
    | true => exact absurd is (single id)
  exact {
    distinct, apart, own, single
    anywhere := fun is => by
      rcases licensed.anywhere is with never | is | ⟨_, is, _⟩
      · exact .inl fun given => by rw [level given]; exact never given
      · subst is; cases found_; exact .inr (.inl (List.length_eq_zero_iff.mp all.symm))
      · exact .inr (.inr (one is))
    plain := fun is => let ⟨_, is, _⟩ := licensed.plain is; one is
    k := fun is => let ⟨_, is, zero, _⟩ := licensed.k is; ⟨fun given => (level given).trans (zero given), one is⟩ }
#print axioms LicensedBlock.links_right
end Language.Kernel
