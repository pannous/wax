/- What lets a block in types what its cases hold of the block's own types: each type that such a value is a function of, over the parameters, the others before it and those before, of a level that leaves the function no higher than the block; and the indices that the value lies at, and those of the case, are such as the type takes.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import licensed_fields
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {types : Nat → Term} {keys : List Int}
namespace Pattern
variable {pattern : Pattern} {block : WrittenBlock}

/-- The header of each type of a block that is let in is a type of some level, with nothing supposed. -/
theorem _root_.Language.Kernel.LicensedBlock.headers_typed (settled : world.Settled) (writes : pattern.Writes block) (bare : ∀ kin ∈ pattern.kinds, (pattern.header kin).frees = []) (licensed : LicensedBlock world block frame found taken) :
    ∀ kin ∈ pattern.kinds, ∃ sort level, Typed world .none (pattern.header kin) sort ∧ Becomes world .none sort (.sort level) := by
  intro kin among
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, each⟩ := licensed.right
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨type, is, header, _⟩ := writes.each place _ (List.getElem?_eq_getElem low)
  obtain ⟨⟨_, _, right⟩, _⟩ := each place type is
  obtain ⟨level, sort, typed, becomes⟩ := right.lies
  rw [header] at typed
  obtain ⟨typed, none_⟩ := typed.unsupposed settled.nameless.bare (bare _ among)
  exact ⟨sort, level, typed, becomes.unsupposed settled.nameless.bare none_ rfl⟩
theorem Says.header_shut (said : pattern.Says) {kin : Kin} (among : kin ∈ pattern.kinds) : (pattern.header kin).frees = [] ∧ (pattern.header kin).loose = 0 :=
  ⟨gathered_frees (fun at_ less => (said.params at_ less).2.1) (gathered_frees (fun at_ less => (said.indices _ among at_ less).2.1) rfl),
    Nat.le_zero.mp (gathered_loose (fun at_ less => by have := (said.params at_ less).1; omega) (gathered_loose (fun at_ less => by have := (said.indices _ among at_ less).1; omega) (Nat.zero_le _)))⟩
/-- What a type of the block is given over variables in a row is such as whatever takes what the type takes takes: that is typed as a function of these and of it, with nothing supposed. -/
theorem row_aimed (settled : world.Settled) (row : InRow h types keys) (ranks : ∀ place, place < keys.length → ∃ sort level, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort level)) {key : Int} {kin : Kin} (known : h key = some (pattern.header kin)) (new : key ∉ keys)
    (shut : (pattern.header kin).frees = [] ∧ (pattern.header kin).loose = 0) (lies : ∃ sort level, Typed world .none (pattern.header kin) sort ∧ Becomes world .none sort (.sort level)) {count : Nat} (long : keys.length = pattern.params + count) {index : Nat → Term} (each : ∀ i, i < kin.indices → (index i).frees = [] ∧ (index i).loose ≤ keys.length)
    {sort : Term} {level : Level} (typed : Typed world h ((pattern.given key count ((List.range kin.indices).map index)).standing keys) sort) (becomes : Becomes world h sort (.sort level)) :
    level = pattern.level ∧ Typed world .none (.gathered true keys.length types (.lambda (pattern.header kin) ((Term.bound 0).applied (binders pattern.params (count + 1) ++ (List.range kin.indices).map fun i => (index i).raised 1 0))))
      (.gathered false keys.length types (.pi (pattern.header kin) (.sort pattern.level))) := by
  -- the variable for the type ends in the block's level
  have ends := typed.of_head settled.zeroed known header_ends (by rw [given, standing_applied]; exact Term.head_applied _ _)
  have still := becomes.ends_still settled.zeroed ends
  subst still
  cases (show level = pattern.level from ends)
  refine ⟨rfl, ?_⟩
  let whole : Nat → Term := fun place => if place < keys.length then types place else (fun _ => pattern.header kin) (place - keys.length)
  have last : whole keys.length = pattern.header kin := ite_eq_right (Nat.lt_irrefl _)
  have stands {values : List Int} : (pattern.header kin).standing values = pattern.header kin := Term.placed_none (Nat.le_of_eq shut.2)
  have longer := (row.alike (others := whole) fun place low => (ite_eq_left low).symm).next new (by rw [last, stands]; exact known) (by rw [last]; exact ⟨shut.1, by omega⟩)
  have size : (keys ++ [key]).length = keys.length + 1 := by simp
  have front : (keys.take pattern.params).length = pattern.params := by rw [List.length_take]; omega
  have back : (keys.drop pattern.params).length = count := by rw [List.length_drop]; omega
  have split : keys = keys.take pattern.params ++ keys.drop pattern.params := (List.take_append_drop ..).symm
  let body : Term := (Term.bound 0).applied (binders pattern.params (count + 1) ++ (List.range kin.indices).map fun i => (index i).raised 1 0)
  have body_ : body.standing (keys ++ [key]) = (pattern.given key count ((List.range kin.indices).map index)).standing keys := by
    simp only [body]
    rw [given, standing_applied, standing_applied]
    refine congr (congrArg Term.applied ?_) (congr (congrArg HAppend.hAppend ?_) ?_)
    · simp [Term.standing, Term.placed]
    · have one := binders_standing (first := keys.take pattern.params) (more := keys.drop pattern.params ++ [key]) (depth := 0)
      have other := binders_standing (first := keys.take pattern.params) (more := keys.drop pattern.params) (depth := 0)
      rw [← List.append_assoc, ← split, List.length_append, back, front] at one
      rw [← split, back, front] at other
      exact one.trans other.symm
    · simp only [List.map_map]
      exact List.map_congr_left fun i among => raised_standing (each i (List.mem_range.mp among)).2
  have bare : body.frees = [] := List.eq_nil_iff_forall_not_mem.mpr fun id is => by
    rcases frees_applied.mp is with is | ⟨one, among, is⟩
    · cases is
    · rcases List.mem_append.mp among with among | among
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases is
      · obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
        rw [Term.raised, renumbered_frees, (each i (List.mem_range.mp less)).1] at is; cases is
  have made := longer.function settled.nameless.bare (fun place low => by
    rw [size] at low
    by_cases less : place < keys.length
    · rw [List.take_append_of_le_length (by omega), show whole place = types place from ite_eq_left less]; exact ranks place less
    · obtain rfl : place = keys.length := by omega
      rw [last, stands]
      obtain ⟨sort, level, typed, becomes⟩ := lies
      exact ⟨sort, level, typed.later nofun, becomes.later nofun⟩) (body := body) (type := .sort pattern.level) bare rfl (Nat.zero_le _) (body_ ▸ typed)
  have parted {function : Bool} {body : Term} : Term.gathered function (keys.length + 1) whole body = .gathered function keys.length types (.gathered function 1 (fun _ => pattern.header kin) body) := (gathered_both (others := fun _ => pattern.header kin)).symm
  rw [size, parted, parted] at made
  exact made
/-- What a block that is let in holds of its own types is typed as `Pattern.Fits` asks: `Fits.arms` with `Right.arms_below`, `Fits.aims` and `Fits.targets`. -/
theorem _root_.Language.Kernel.LicensedBlock.held_fit (settled : world.Settled) (writes : pattern.Writes block) (single : pattern.types.Nodup) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) (licensed : LicensedBlock world block frame found taken) :
    ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, (∀ own, own < shape.holds →
        (∃ rank : Nat → Level, ∀ place, place < shape.arms own → (shape.arm own place).Ranked world (fun function body => pattern.among function shape (shape.before false (shape.own_at own)) (.gathered function place (shape.arm own) body)) (rank place) ∧ ∀ given, (Level.imax (rank place) pattern.level).value given ≤ pattern.level.value given) ∧
        pattern.Aimed world (pattern.kin (shape.kin own)) shape (shape.before false (shape.own_at own)) (shape.arms own) (shape.arm own) (shape.aim own)) ∧
      pattern.Aimed world kin shape shape.fields 0 (fun _ => .sort .zero) shape.target := by
  intro kin among shape inside
  have bare := settled.nameless.bare
  have headers := licensed.headers_typed settled writes fun kin among => (said.header_shut among).1
  obtain ⟨at_kin, _, rfl⟩ := List.getElem_of_mem among
  obtain ⟨at_shape, _, rfl⟩ := List.getElem_of_mem inside
  have there := List.getElem?_eq_getElem (l := pattern.kinds) ‹_›
  obtain ⟨h, keys, checked⟩ := licensed.checked settled writes single said names at_kin _ there at_shape _ (List.getElem?_eq_getElem _)
  have level := (licensed.pattern_found settled.zeroed settled.followed writes single said.own at_kin _ there).1
  generalize pattern.kinds[at_kin].cases[at_shape] = shape at *
  generalize pattern.kinds[at_kin] = kin at *
  constructor
  · intro own few
    obtain ⟨key, known, new, sort, rank, typed, becomes, under⟩ := checked.own own few
    have which := said.own _ among _ inside own few
    have among' : pattern.kin (shape.kin own) ∈ pattern.kinds := kin_is which ▸ List.getElem_mem which
    have before_ : shape.before false (shape.own_at own) ≤ shape.fields := Shape.before_low
    have long : (keys.take (pattern.params + shape.before false (shape.own_at own))).length = pattern.params + shape.before false (shape.own_at own) := by rw [List.length_take, checked.long]; omega
    have first := checked.rowed.first (pattern.params + shape.before false (shape.own_at own))
    have ranks : ∀ place, ∃ rank : Level, place < pattern.params + shape.before false (shape.own_at own) → ∃ sort, Typed world h ((pattern.row shape place).standing ((keys.take (pattern.params + shape.before false (shape.own_at own))).take place)) sort ∧ Becomes world h sort (.sort rank) := fun place => by
      by_cases low : place < pattern.params + shape.before false (shape.own_at own)
      · obtain ⟨sort, rank, typed, becomes, _⟩ := checked.ranks place (by rw [checked.long]; omega)
        exact ⟨rank, fun _ => ⟨sort, by rwa [List.take_take, Nat.min_eq_left (by omega)], becomes⟩⟩
      · exact ⟨.zero, fun less => absurd less low⟩
    generalize keys.take (pattern.params + shape.before false (shape.own_at own)) = row at *
    generalize before_is : shape.before false (shape.own_at own) = before at *
    let whole : Nat → Term := fun place => if place < pattern.params + before then pattern.row shape place else shape.arm own (place - (pattern.params + before))
    have arm (place : Nat) : whole (row.length + place) = shape.arm own place := by simp only [whole]; rw [ite_eq_right (by omega), long, Nat.add_sub_cancel_left]
    have arms := said.arms _ among _ inside own few
    have aims := said.aims _ among _ inside own few
    rw [before_is] at arms aims
    obtain ⟨after, more, rank', sort', level', count, longer, ranks', _, known', new', typed', becomes', levels⟩ := InRow.longer (types := whole) bare settled.nameless settled.zeroed (named := key) (type := pattern.header (pattern.kin (shape.kin own))) (last := pattern.given key (before + shape.arms own) ((List.range (pattern.kin (shape.kin own)).indices).map (shape.aim own)))
      (fun id is => by
        rcases frees_applied.mp is with is | ⟨one, among, is⟩
        · exact List.mem_singleton.mp is
        · rcases List.mem_append.mp among with among | among
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases is
          · obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
            rw [(aims i (List.mem_range.mp less)).2.1] at is; cases is) (said.header_shut among').1 (shape.arms own) (rank := fun place => (ranks place).choose)
      (first.alike fun place low => (ite_eq_left (long ▸ low)).symm) (fun place low => by rw [show whole place = _ from ite_eq_left (long ▸ low)]; exact (ranks place).choose_spec (long ▸ low)) known
      (fun place low => by rw [arm]; exact ⟨(arms place low).2.1, by have := (arms place low).1; omega⟩) (by simp only [arm]; exact typed) becomes
    have size : (row ++ more).length = pattern.params + before + shape.arms own := by rw [List.length_append, long, count]
    obtain ⟨rfl, aimed⟩ := row_aimed settled longer (fun place low => let ⟨sort, is⟩ := ranks' place low; ⟨sort, _, is⟩) known' (fun is => (List.mem_append.mp is).elim new new') (said.header_shut among') (headers _ among') (count := before + shape.arms own) (by omega)
      (fun i less => ⟨(aims i less).2.1, by have := (aims i less).1; omega⟩) typed' becomes'
    -- a row of so many, and then of the first arms
    have over {function : Bool} {place : Nat} {body : Term} : Term.gathered function (pattern.params + before + place) whole body = pattern.among function shape before (.gathered function place (shape.arm own) body) := by
      rw [among_row]; exact gathered_both.symm
    refine ⟨⟨fun place => rank' (row.length + place), fun place low => ⟨?_, fun given => ?_⟩⟩, ?_⟩
    · have long_ : ((row ++ more).take (row.length + place)).length = pattern.params + before + place := by rw [List.length_take, size]; omega
      have at_ : row.length + place < (row ++ more).length := by omega
      obtain ⟨sort, typed, becomes⟩ := ranks' _ at_
      rw [arm] at typed
      have made := (longer.first (row.length + place)).rank bare settled.closed (fun early less => by
        obtain ⟨sort, is⟩ := ranks' early (by omega)
        exact ⟨sort, _, by rw [List.take_take, Nat.min_eq_left (by omega)]; exact is⟩) (arms place low).2.1 typed becomes
      rw [long_] at made
      exact (show (Term.gathered · (pattern.params + before + place) whole) = _ from funext fun _ => funext fun _ => over) ▸ made
    · show (if pattern.level.value given = 0 then 0 else _) ≤ _
      split
      · exact Nat.zero_le _
      · next some_ =>
        have most := (levels given some_).2 place low
        have := under.elim (fun zero => absurd ((level given).trans (zero given)) some_) fun most => level given ▸ most given
        exact Nat.max_le.mpr ⟨Nat.le_trans most this, Nat.le_refl _⟩
    · rw [size, over, over] at aimed; exact aimed
  · obtain ⟨key, known, new, sort, rank, typed, becomes⟩ := checked.made
    have targets := said.targets _ among _ inside
    obtain ⟨_, aimed⟩ := row_aimed settled checked.rowed (fun place low => let ⟨sort, rank, typed, becomes, _⟩ := checked.ranks place low; ⟨sort, rank, typed, becomes⟩) known new (said.header_shut among) (headers _ among) checked.long
      (fun i less => ⟨(targets i less).2.1, by have := (targets i less).1; rw [checked.long]; omega⟩) typed becomes
    rw [checked.long, ← among_row, ← among_row] at aimed
    exact aimed
#print axioms LicensedBlock.held_fit
end Pattern
end Language.Kernel
