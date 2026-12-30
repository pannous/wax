/- A world that came by the rules' steps proves no falsehood: with equalities, whatever promises were kept later, and where a value of its type vouches for whatever is only supposed. -/
import placed
import shortcuts
import quotients_stand
import derivations
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {E : Env ζ} {E' : Env ζ'} {pre : Env.Prefix E E'}
/-! ### Consistent -/

variable {world : World} {all : Dependences} {ground : Int → Prop} {values vouching : Int → Option Term} {words : Meanings ζ}
/-- The value a declaration was let in with, or the one that vouches for it where it is only supposed. -/
def vouched_values (world : World) (values vouching : Int → Option Term) : Int → Option Term := fun id => match values id with
  | some value => some value
  | none => match world.declared id with
    | some ⟨_, _, .postulate⟩ => vouching id
    | _ => none
theorem vouched_told (history : world.History ground all values) {id : Int} {declared : Declared} (apart : ¬ ground id) (known : world.declared id = some declared) :
    (∀ value operation, vouched_values world values vouching id = some value → declared.kind ≠ .texts operation) ∧ ∀ used, Uses (declared.type :: (vouched_values world values vouching id).toList) used → (all.vouched vouching).Names id used := by
  obtain ⟨operates, names⟩ := history.told apart known
  unfold vouched_values
  cases is : values id with
  | some value => exact ⟨fun _ operation _ => operates value operation is, fun used uses => Dependences.vouched_names.mpr (.inl (names used (by rw [is]; exact uses)))⟩
  | none =>
    obtain ⟨levels, type, kind⟩ := declared
    have type_ : ∀ used, type.uses used → (all.vouched vouching).Names id used := fun used uses => Dependences.vouched_names.mpr (.inl (names used ⟨_, List.mem_cons_self, uses⟩))
    rw [known]
    cases kind with
    | postulate =>
      refine ⟨fun _ _ _ => nofun, fun used ⟨term, among, uses⟩ => ?_⟩
      rcases List.mem_cons.mp among with rfl | among
      · exact type_ used uses
      · exact Dependences.vouched_names.mpr (.inr ⟨term, by simpa using among, uses⟩)
    | _ => exact ⟨fun _ _ is => (by cases is), fun used ⟨term, among, uses⟩ => type_ used (by simp at among; exact among ▸ uses)⟩
/-- Each constant of the whole world has its type once each that is only supposed is read as the value that vouches for it: that one was judged where the others were whatever they may be. -/
theorem World.Grew.vouched_typed (full : Full E) (rests : world.Rests ℓ ground E words) (grew : world.Grew ground all values) (vouched : world.Vouched all ground vouching) {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0}
    (grounded : ∀ id, ground id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels) (reads : ∀ id declared, ¬ ground id → world.declared id = some declared → ReadAs ℓ E words constant id declared (vouched_values world values vouching id)) : Reads ℓ E words constant world ground values := by
  have history := grew.history
  have founded : WellFounded fun used id => (all.vouched vouching).Names id used := by simpa only [Dependences.vouched_names] using vouched.founded
  have self : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
  -- each, once all it comes to is read as what vouches for it: the rest is read as some value of its type
  have supposed : ∀ id last, (all.vouched vouching).Reaches id last → ∀ declared, ¬ ground last → world.declared last = some declared → declared.kind = .postulate → values last = none → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length →
      E[#t[]] ⊢ constant last levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop := fun id => by
    induction founded.apply id with
    | intro id _ ih =>
      intro last reaches
      cases reaches with
      | through names rest => exact ih _ names last rest
      | here =>
        intro declared apart known kind none_ levels long
        let kept : Int → Prop := fun other => ground other ∨ ∃ used, (all.vouched vouching).Names id used ∧ (all.vouched vouching).Reaches used other
        have told := fun other declared (stays : ¬ kept other) (is : world.declared other = some declared) => history.told (fun inside => stays (.inl inside)) is
        obtain ⟨as_before, anew_⟩ := anew_is (E := E) (words := words) (constant := constant) (kept := kept) founded fun other declared stays is => ⟨(told other declared stays is).1, fun used uses => Dependences.vouched_names.mpr (.inl ((told other declared stays is).2 used uses))⟩
        generalize anew E words constant world kept values founded = now at as_before anew_
        have further {used other last : Int} (reaches : (all.vouched vouching).Reaches used other) (names : (all.vouched vouching).Names other last) : (all.vouched vouching).Reaches used last := by
          induction reaches with
          | here => exact .through names .here
          | through step _ ih => exact .through step (ih names)
        have before : Reads ℓ E words now world ground values := ⟨fun other inside {_} levels => (as_before other (.inl inside) levels).trans (grounded other inside levels), fun other declared apart' is => by
          by_cases stays : kept other
          · obtain ⟨used, names, reaches⟩ := stays.resolve_left apart'
            have named := (vouched_told (vouching := vouching) history apart' is).2
            have alike := fun last uses {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => as_before last (.inr ⟨used, names, further reaches (named last uses)⟩) levels
            have read := (reads other declared apart' is).alike (as_before other stays) alike
            cases value : values other with
            | some value_ => rwa [show vouched_values world values vouching other = some value_ by simp only [vouched_values, value]] at read
            | none =>
              refine ⟨read.short, nofun, read.operates, fun kind' _ levels long _ => ?_⟩
              rw [as_before other stays, show declared.type.means (words.but now) (by_name declared.levels levels) (fun _ => .prop) = declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => (.prop : Expr ζ _ 0) from
                Term.meant_named fun part inside _ levels => alike _ ⟨_, List.mem_cons_self, Term.uses_named inside⟩ levels]
              exact ih used names other reaches declared apart' is kind' value levels long
          · exact anew_ other declared stays is full⟩
        obtain ⟨value, is, licensed⟩ := (vouched.each id declared known kind).resolve_left apart
        have value_is : vouched_values world values vouching id = some value := by
          obtain ⟨_, _, _⟩ := declared; cases kind; simp only [vouched_values, none_, known, is]
        have all_ := rests.all_stand self history before (grew.typed full rests self before)
        have takes : Takes ℓ E (words.but now) world := fun _ _ _ _ _ _ => all_
        have holds {given_ : String → Metalean.Level ℓ} {t : Term} : Holds E (words.but now) world given_ #t[] (fun _ => .prop) .none t := ⟨fun _ _ => all_ _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
        obtain ⟨_, _, type_typed, _⟩ := licensed.typed
        obtain ⟨_, value_typed, same⟩ := licensed.valued value rfl
        have t_ := (type_typed.sound rests.shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))).1
        obtain ⟨v_, whole, _, _⟩ := value_typed.sound rests.shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))
        obtain ⟨_, g_⟩ := v_.regular
        have typed := Defeq.defeqDF (same.sound rests.shut takes rests.sane .nil whole type_typed.whole holds holds g_ t_) v_
        have named := (vouched_told (vouching := vouching) history apart known).2
        have alike : ∀ t ∈ [declared.type, value], t.means (words.but now) (by_name declared.levels levels) (fun _ => .prop) = t.means (words.but constant) (by_name declared.levels levels) fun _ => (.prop : Expr ζ ℓ 0) := fun t among =>
          Term.meant_named fun part inside _ levels => as_before _ (.inr ⟨_, named _ ⟨t, by rw [value_is]; exact among, Term.uses_named inside⟩, .here⟩) levels
        rw [alike declared.type (by simp), alike value (by simp)] at typed
        rw [(reads id declared apart known).gives value value_is levels long]; exact typed
  exact ⟨grounded, fun id declared apart known => by
    have read := reads id declared apart known
    cases value : values id with
    | some value_ => rwa [show vouched_values world values vouching id = some value_ by simp only [vouched_values, value]] at read
    | none => exact ⟨read.short, nofun, read.operates, fun kind _ levels long _ => supposed id id .here declared apart known kind value levels long⟩⟩
#print axioms World.Grew.vouched_typed
/-- Each value a declaration was let in with is one of no ground, closed, and names no level parameter but its declaration's. -/
theorem World.Grew.values_shut (grew : world.Grew ground all values) : ∀ id value, values id = some value → ¬ ground id ∧ ∀ declared, world.declared id = some declared → value.Shut declared.levels := by
  induction grew with
  | start => exact fun _ _ => nofun
  | wider _ _ fewer ih => exact fun id value is => ⟨(ih id value is).1, fun declared known => (ih id value is).2 _ ((fewer id declared known).resolve_left (ih id value is).1)⟩
  | @declares _ _ _ id declared _ _ offered _ apart _ _ _ licensed _ ih =>
    intro other value is
    by_cases same : other = id
    · subst same
      have is : offered = some value := (ite_eq_left rfl).symm.trans is
      obtain ⟨_, typed, _⟩ := licensed.valued value is
      refine ⟨apart, fun declared known => ?_⟩
      cases World.with_here.symm.trans known
      exact ⟨typed.whole, List.eq_nil_iff_forall_not_mem.mpr fun id inside => typed.known id inside rfl, licensed.owns _ (by simp [is])⟩
    · have is := (ite_eq_right same).symm.trans is
      exact ⟨(ih other value is).1, fun declared known => (ih other value is).2 _ ((World.with_apart same).symm.trans known)⟩
variable {chains : List Links} {layers : List Layer} {equalities : List Equating}
variable {parting : Option Parting}
/-- What is no type with cases stands by itself: the type of the texts, the quotients, and each declaration let in by itself. -/
theorem World.Linked.lets (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values) : world.Lets (grounds chains layers equalities) := fun id declared known => (grew.lets id declared known).elim (fun inside => by
    rcases inside with (inside | is) | ⟨one, among, inside⟩
    · exact .inl inside
    · obtain ⟨_, same, there, _⟩ := linked.texts _ is
      cases same; cases known.symm.trans there
      exact .inr (Declared.lone_by (law := false) (offered := none) .supposed (by simp [Term.Owns, Term.parameters, Level.parameters]))
    · exact .inr ((divided.right one among).2.1.lone inside known)) .inr
/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values, types whose cases hold nothing or one value of the type itself, types whose fields name types declared before, equalities, quotients, texts and the counts' literals, whatever was promised first, where a value of its type vouches for whatever else is only supposed; nor in one where functions are computed at once besides, whose own values compute to the same once what is opaque is opened. -/
theorem consistent_world {bound : World} (is : bound.unbound = world) (computed : bound.Computed values) (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values)
    (vouched : world.Vouched all (fun id => world.block id ≠ none ∨ world.text = some (.constant id []) ∨ ∃ one ∈ parting, id ∈ one.ids) vouching) : ¬ ∃ proof, Typed bound .none proof falsehood := by
  have lets := linked.lets divided grew
  have shut : world.Shut := linked.settled.shut (linked.owned lets)
  have based := linked.based lets
  have history := grew.history
  have vouched : world.Vouched all (world.basis chains layers equalities parting) vouching := ⟨fun id declared known kind => (vouched.each id declared known kind).imp_left fun is => is.elim (fun is => .inl (.inl (linked.blocks_ground is))) (Or.imp_left .inr), vouched.founded⟩
  obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, before_, η, own, formed⟩ := linked.placed_divided lets shut
  -- the same types where every type has a value
  let pre : Env.Prefix E (Full.of E) := .step .refl
  let placed' := placed.moved pre (Full.sane placed.sane)
  have own' : ((Full.of E).get (η.map pre.sigs)).eqHead = placed'.same := by rw [Env.get_map pre, Entry.eqHead_map, own]; rfl
  obtain ⟨plain, formed', alike⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre (Full.sane placed.sane)) fun _ among => (linked.patterned _ among).1.said
  let words := plain.divided parting (η.map pre.sigs) placed'.same
  obtain ⟨projection_is, number_is, text_is, but_is, constant_is⟩ : words.projection = plain.projection ∧ _ := Meanings.divided_apart
  have self : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
  have rests : world.Rests 0 (world.basis chains layers equalities parting) (Full.of E) words := linked.rests lets shut linked.laid (fun _ => id) divided formed' own' self (fun id is => ⟨.inl (linked.blocks_ground is), fun known => known⟩)
    (fun id declared facts known kind => (grew.lets id declared known).resolve_right fun lone => lone.bare facts kind) fun one among => ⟨rfl, (divided.right one among).2.1⟩
  have founded : WellFounded fun used id => (all.vouched vouching).Names id used := by simpa only [Dependences.vouched_names] using vouched.founded
  obtain ⟨as_before, anew_⟩ := anew_is (E := Full.of E) (words := words) (constant := words.constant) (world := world) (kept := world.basis chains layers equalities parting) (values := vouched_values world values vouching) founded fun id declared apart known => vouched_told history apart known
  have old_step := fun id {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => anew_step (E := Full.of E) (words := words) (constant := words.constant) (world := world) (kept := world.basis chains layers equalities parting) (values := vouched_values world values vouching) (founded := founded) id levels
  generalize anew (Full.of E) words words.constant world (world.basis chains layers equalities parting) (vouched_values world values vouching) founded = constant at as_before anew_ old_step
  have reads := grew.vouched_typed (Full.is placed.sane) rests vouched as_before fun id declared apart known => anew_ id declared apart known (Full.is placed.sane)
  have all_ := rests.all_stand self history reads (grew.typed (Full.is placed.sane) rests self reads)
  subst is
  have shut_values := grew.values_shut
  have all_ := Stands.bound computed (shut.opened fun id declared value known _ is => (shut_values id value is).2 declared known) (Full.sane placed.sane) all_
    (Stands.opened all_ fun id declared value known _ is levels long => (reads.each id declared (shut_values id value is).1 known).gives value is levels long)
  rintro ⟨proof, typed⟩
  have proven := (typed.sound shut.bound (fun _ _ _ _ _ _ => all_) (Full.sane placed.sane) .nil (given_ := fun _ => (.zero : Metalean.Level 0)) (free := fun _ => .prop) ⟨fun id _ => all_ id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩).1
  -- and what is read is of the smaller environment, which proves no falsehood
  have built_ := formed.words_built linked (fun _ => id) (ℓ := 0)
  have words_old : ∀ id (levels : List (Metalean.Level 0)), Old pre (words.constant id levels) := fun id levels => by
    by_cases inside : ∃ one ∈ parting, id ∈ one.ids
    · obtain ⟨one, among, inside⟩ := inside
      rw [show words.constant id levels = _ from Meanings.divided_own among inside levels]
      refine ⟨one.reading η placed.same id levels, ?_, Parting.reading_map⟩
      rcases Parting.reading_typed (parting := one) placed.same_at own (id := id) (levels := levels) with is | ⟨_, typed⟩
      · rw [is]; exact .app (.sort _) (.sort _)
      · exact .of typed
    · rw [constant_is id inside]; exact ⟨_, built_.1 id levels, alike.constant id trivial levels⟩
  have number_old : ∀ count, Old pre (words.number count : Expr _ 0 0) := fun count => by rw [number_is]; exact ⟨_, built_.2.1 count, alike.number count⟩
  have text_old : ∀ value, Old pre (words.text value : Expr _ 0 0) := fun value => by rw [text_is]; exact ⟨_, built_.2.2 value, alike.text value⟩
  have projection_old : ∀ owner field, (∀ {n : Nat} (e : Expr _ 0 n), words.projection owner field e = untyped) ∨ ∃ place, ∀ {n : Nat} (e : Expr _ 0 n), words.projection owner field e = .proj place e := fun owner field => by
    rw [projection_is]
    exact (formed'.part (fun _ _ {_ _} _ => rfl) owner field).imp (fun is {_} e => is e) fun is => ⟨(field - 1).toNat, fun {_} e => is e⟩
  have constant_old : ∀ id (levels : List (Metalean.Level 0)), Old pre (constant id levels) := fun id => by
    induction founded.apply id with
    | intro id _ ih =>
      intro levels
      rw [old_step]
      unfold step
      split
      · exact words_old id levels
      next apart =>
      split
      · exact .untyped
      next declared known =>
      split
      · exact words_old id levels
      split
      · split
        · dsimp only
          refine Term.meant_old (fun part inside levels => ?_) ?_ ?_ ?_ (fun _ => ⟨.prop, .sort _, rfl⟩) fun _ => ⟨.prop, .sort _, rfl⟩
          · simp only [Meanings.but]
            split
            · next names => exact ih _ names levels
            · exact ⟨.prop, .sort _, rfl⟩
          · exact number_old
          · exact text_old
          · exact projection_old
        · next operates _ _ none_ =>
          -- nothing is only supposed any more
          exfalso
          obtain ⟨⟨law, by_⟩, _⟩ := (history.each id declared known).resolve_left apart
          unfold vouched_values at none_
          cases value : values id with
          | some _ => rw [value] at none_; cases none_
          | none =>
            rw [value] at none_ by_
            generalize kind : declared.kind = what at by_
            cases by_ with
            | supposed =>
              obtain ⟨_, _, _⟩ := declared
              cases kind
              obtain ⟨_, is, _⟩ := (vouched.each id _ known rfl).resolve_left apart
              rw [known] at none_; simp only [is] at none_; cases none_
            | texts operation => exact operates ⟨operation, kind⟩
      · exact .untyped
  have old : Old pre (proof.means (words.but constant) (fun _ => (.zero : Metalean.Level 0)) fun _ => (.prop : Expr _ 0 0)) :=
    Term.meant_old (M := words.but constant) (fun _ _ => constant_old _) number_old text_old projection_old (fun _ => ⟨.prop, .sort _, rfl⟩) fun _ => ⟨.prop, .sort _, rfl⟩
  obtain ⟨before, built, is⟩ := old
  rw [← is] at proven
  have lower := (built.lowers (pre := pre) placed.sane (Full.sane placed.sane) (τ := Subst.id) (Γ := .nil) .nil fun i => i.elim0).check (A := .falseTy) placed.sane (Full.sane placed.sane) .nil ⟨_, .forallEDF .sortDF (.var .sortDF) (.var .sortDF)⟩ (by rw [Expr.subst_id]; exact proven)
  rw [Expr.subst_id] at lower
  have m := ClassicalEnv.model.{0}.extend since axiomless placed.sane
  simpa using (m.soundness (m.separates placed.sane) (t := .falseTy) lower ![] .nil).mem
#print axioms consistent_world
/-- The same where nothing else is only supposed: what `World.Came.linked` gives. What has the type of the quotients is vouched for by the type itself. -/
theorem consistent_world_plain (linked : world.Linked chains layers equalities) (divided : world.Divided chains layers equalities parting) (grew : world.Grew (world.basis chains layers equalities parting) all values)
    (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ one ∈ parting, id ∈ one.ids) ∨ declared.type = Quotients.former) : ¬ ∃ proof, Typed world .none proof falsehood := by
  refine consistent_world (vouching := fun _ => some Quotients.carrier) (World.unbound_same linked.shortcuts) (fun id kind _ known => absurd known (linked.shortcuts id kind)) linked divided grew ⟨fun id declared known kind => ?_, ?_⟩
  · rcases supposes_nothing id declared known kind with is | is | is | is
    · exact .inl (.inl is)
    · exact .inl (.inr (.inl is))
    · exact .inl (.inr (.inr is))
    · have own := (linked.owned (linked.lets divided grew)).types _ _ known
      obtain ⟨levels, type, _⟩ := declared
      cases kind; cases is
      exact .inr ⟨_, rfl, Quotients.carrier_vouches own⟩
  · have none_ : ∀ used, ¬ ∃ value, some Quotients.carrier = some value ∧ value.uses used := fun used ⟨_, is, uses⟩ => by cases is; exact Quotients.carrier_bare used uses
    simpa only [none_, or_false] using grew.history.founded
#print axioms consistent_world_plain
end Language.Kernel
