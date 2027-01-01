/- Types that were let in by a world with more than their ground, promises among it: they are well said in an environment that declares the ground alone. Where every type has a value all of that world stands, so what they say has its type there; and as it names the ground alone it has it in the smaller environment. -/
import built
import quotients_stand
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {E : Env ζ} {world : World} {chains : List Links} {layers older : List Layer} {equalities : List Equating} {parting : Option Parting}
/-! ### A world the rules came by rests on the types declared first -/

/-- A world within this one, each type with cases of which is one of the first of these, rests on them, however what else it has is read: on them and, at levels given without parameters, on the quotients. -/
theorem World.Linked.rests (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) (laid : world.Laid chains equalities older) (less : ∀ layer ∈ older, layer ∈ layers) (divided : world.Divided chains older equalities parting) 
    {placed : Placed world chains E} {plain : Meanings ζ} (formed : Formed E (placed.words equalities) older plain) {η : Head ζ .init_quot} (own : (E.get η).eqHead = placed.same)
    {was : World} (within : was.Within world) (blocks : ∀ id, was.block id ≠ none → world.ground chains older equalities id ∧ (world.declared id ≠ none → was.declared id ≠ none))
    (alone : ∀ id declared facts, was.declared id = some declared → declared.kind = .recursor facts → world.basis chains older equalities parting id) (bare : ∀ one ∈ parting, ℓ = 0 ∧ one.Declared was) : was.Rests ℓ (world.basis chains older equalities parting) E (plain.divided parting η placed.same) := by
  obtain ⟨projection_is, _, _, but_is, constant_is⟩ : (plain.divided parting η placed.same).projection = plain.projection ∧ _ := Meanings.divided_apart
  have wider : ∀ id, world.ground chains older equalities id → world.ground chains layers equalities id := fun id => Or.imp_left (Or.imp_right (Or.imp_left fun ⟨layer, among, inside⟩ => ⟨layer, less layer among, inside⟩))
  have singles : ∀ id, was.single id ≠ none → was.block id ≠ none := fun id is none_ => is (by simp [World.single, none_])
  have beside {id : Int} (is : world.ground chains older equalities id) : ¬ ∃ one ∈ parting, id ∈ one.ids := fun ⟨one, among, inside⟩ => divided.apart one among id inside is
  have first : was.Based (world.ground chains older equalities) := {
    recursors := fun id declared facts known kind => by
      have there := within.known (names := declared.levels) (type := declared.type) (kind := declared.kind) known (by rw [kind]; nofun)
      rcases alone id declared facts known kind with is | ⟨one, among, inside⟩
      · exact linked.recursors_ground laid is there kind
      · exact absurd kind (((divided.right one among).2.1.lone inside there).bare _)
    singles := fun id is => (blocks id (singles id is)).1
    shortcuts := fun id kind is => absurd (within.shortcut is) (linked.shortcuts id kind)
    counts := fun _ known id is => by
      obtain ⟨links, among, _, _, _, _, _, number_, _⟩ := linked.counts _ (within.counting known)
      rw [number_] at is; cases is; exact .inl (.inl ⟨links, among, Links.type_among⟩)
    texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ (within.text known); exact .inr (by rw [within.text known, show id = _ from is]) }
  exact {
    based := first.wider fun _ => .inl
    shut := within.shut (fun id is => (blocks id (singles id is)).2 (by
      obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp is
      obtain ⟨_, _, there, _⟩ := linked.settled.whole.structures _ _ (within.single known)
      rw [there]; nofun)) shut
    truths := fun truth ⟨yes, no, kind, truths, there⟩ id uses => by
      obtain ⟨links, among, one, two, names, holds, _, same, _⟩ := linked.truths _ _ (within.truths truths)
      injection same with same
      subst same
      have known := (linked.stand _ among).2.case_is one
      obtain ⟨_, there, _⟩ := within.declared there
      have is : truth = links.word links.type := (congrArg Declared.type (Option.some.inj (there.symm.trans known))).trans (congrArg links.case_type holds)
      subst is
      exact .inl (.inl (.inl ⟨links, among, by rw [show id = links.type from uses]; exact Links.type_among⟩))
    sane := placed.sane
    part := fun id apart field {_ _} e => by
      rw [projection_is]
      exact (formed.only id (fun pattern among inside => apart (.inl (.inl (.inr (.inl ⟨.types pattern, among, Pattern.types_among inside⟩))))) (fun _ {_ _} _ => rfl) field e)
    stands := fun constant reads => by
      rw [but_is]
      obtain ⟨grounded, operated⟩ := linked.grounded lets laid less shut placed (placed.steady linked) formed constant fun id is {_} levels => (reads id (.inl is) levels).trans (constant_is id (beside is) levels)
      refine ⟨fun id inside => ?_, fun id declared operation known kind here => (operated id declared operation (within.known (names := declared.levels) (type := declared.type) (kind := declared.kind) known (by rw [kind]; nofun)) kind fun {_} levels => (here levels).trans (constant_is id (fun ⟨one, among, inside⟩ => ?_) levels)).narrower within⟩
      · rcases inside with is | ⟨one, among, inside⟩
        · exact (grounded id is).narrower within
        · obtain ⟨rfl, had⟩ := bare one among
          obtain ⟨distinct, declared, equating, among', equal⟩ := divided.right one among
          have equality : world.ground chains older equalities one.equality := .inl (.inr (.inr ⟨equating, among', equal ▸ Equating.type_among⟩))
          refine Parting.all_stand (M := plain.but constant) placed.same_at own placed.sane first had (divided.apart one among) ⟨distinct, fun id inside {_} levels => (reads id (.inr ⟨one, among, inside⟩) levels).trans (Meanings.divided_own among inside levels), fun {_} level => ?_⟩
            (fun id inside => fun field {_ _} e => formed.only id (fun pattern among' inside' => divided.apart one among id inside (.inl (.inr (.inl ⟨.types pattern, among', Pattern.types_among inside'⟩)))) (fun _ {_ _} _ => rfl) field e) id inside
          refine (reads _ (.inl equality) _).trans ((constant_is _ (beside equality) _).trans (((formed.apart fun pattern among other => ?_).1 _).trans ?_))
          · exact linked.beside _ among' _ (equal ▸ Equating.type_among) (.inr ⟨pattern, less _ among, other⟩)
          · refine (readings_equating linked among' (equal ▸ Equating.type_among)).trans ?_
            rw [equal, Equating.reading, ite_eq_left rfl]; simp [by_name]
      · have there := within.known (names := declared.levels) (type := declared.type) (kind := declared.kind) known (by rw [kind]; nofun)
        rcases (divided.right one among).2.1.which inside there with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases kind.symm.trans (congrArg Declared.kind is) }

/-! ### What such a world judged is well said over the first types alone -/

theorem Links.deeper_built {E : Env ζ} {bound : Nat → Expr ζ ℓ n} (each : ∀ index, Built E (bound index)) : ∀ (count index : Nat), Built E (Links.deeper bound count index)
  | 0, index => each index
  | count + 1, 0 => .var _
  | count + 1, index + 1 => (Links.deeper_built each count index).renamed _
/-- What types say is built of the words it is read by. -/
theorem Pattern.text_built {pattern : Pattern} {M : Meanings ζ} (constants : ∀ id (levels : List (Metalean.Level pattern.names.length)), Built E (M.constant id levels)) (number : ∀ count, Built E (M.number count : Expr ζ pattern.names.length 0)) (text : ∀ value, Built E (M.text value : Expr ζ pattern.names.length 0))
    (part : ∀ id field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e) : (pattern.text M).Built E := by
  have prop {n count : Nat} : Built E ((.prop : Expr ζ pattern.names.length n).wkN count) := by rw [Expr.wkN_eq_subst]; exact (Built.sort _).put fun _ => .var _
  have built {n : Nat} {t : Term} {free : Int → Expr ζ pattern.names.length n} {bound : Nat → Expr ζ pattern.names.length n} (frees : ∀ id, Built E (free id)) (bounds : ∀ index, Built E (bound index)) : Built E (t.meant M (own_level pattern.names) free bound) :=
    .meant (fun part _ => constants part.1) number text part frees bounds
  have wk {n count : Nat} {e : Expr ζ pattern.names.length n} (built : Built E e) : Built E (e.wkN count) := by rw [Expr.wkN_eq_subst]; exact built.put fun _ => .var _
  have inside_ : ∀ index, Built E (Pattern.inside ζ pattern.names.length pattern.params index) := Links.deeper_built (fun _ => .sort _) _
  exact {
    params := .ofEntries fun _ => built (fun _ => prop) (Links.deeper_built (fun _ => .sort _) _)
    indices := fun _ => .ofEntries fun _ => built (fun _ => wk prop) (Links.deeper_built inside_ _)
    field := fun _ _ => built (fun _ => wk prop) (Links.deeper_built inside_ _)
    arm := fun _ _ _ => built (fun _ => wk (wk prop)) (Links.deeper_built (Links.deeper_built inside_ _) _)
    aim := fun _ _ _ => built (fun _ => wk (wk prop)) (Links.deeper_built (Links.deeper_built inside_ _) _)
    target := fun _ _ => built (fun _ => wk prop) (Links.deeper_built inside_ _) }
/-- Types that a world which this one has all of let in are well said in an environment that declares the types before them, whatever else that world had. -/
theorem Pattern.Judged.right (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) (laid : world.Laid chains equalities older) (less : ∀ layer ∈ older, layer ∈ layers) {placed : Placed world chains E} {M : Meanings ζ} (formed : Formed E (placed.words equalities) older M)
    {pattern : Pattern} (judged : pattern.Judged world chains older equalities) (right : pattern.Right) : (pattern.text M).Right E := by
  obtain ⟨was, parting, all, values, within, blocks, divided, bare, grew, fits⟩ := judged.judged
  -- the same types where the quotients are and every type has a value
  have sane : (E.snoc (.init_quot placed.same)) ⊢ ok := .snoc placed.sane (.quot placed.same_at)
  let last : Env.Prefix (E.snoc (.init_quot placed.same)) (Full.of (E.snoc (.init_quot placed.same))) := .step .refl
  let pre : Env.Prefix E (Full.of (E.snoc (.init_quot placed.same))) := .step (.step .refl)
  have sane' := Full.sane sane
  let placed' := placed.moved pre sane'
  let η : Head _ .init_quot := (.here : Head (ζ.snoc .init_quot) .init_quot).map last.sigs
  have own : ((Full.of (E.snoc (.init_quot placed.same))).get η).eqHead = placed'.same := by
    rw [Env.get_map last, Entry.eqHead_map, Env.get_here]; rfl
  obtain ⟨plain, formed', alike⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre sane') fun _ among => (linked.patterned _ (less _ among)).1.said
  have history := grew.history
  have rests := linked.rests lets shut laid less divided (ℓ := pattern.names.length) formed' own within blocks (fun id declared facts known kind => (grew.lets id declared known).resolve_right fun lone => lone.bare facts kind) fun one among => ⟨by rw [(bare one among).1]; rfl, (bare one among).2⟩
  obtain ⟨projection_is, number_is, text_is, but_is, constant_is⟩ : (plain.divided parting η placed'.same).projection = plain.projection ∧ _ := Meanings.divided_apart
  generalize plain.divided parting η placed'.same = words at rests projection_is number_is text_is but_is constant_is
  obtain ⟨as_before, anew_⟩ := anew_is (E := Full.of (E.snoc (.init_quot placed.same))) (words := words) (constant := words.constant) (world := was) (kept := world.basis chains older equalities parting) (values := values) history.founded fun id declared apart known => history.told apart known
  generalize anew (Full.of (E.snoc (.init_quot placed.same))) words words.constant was (world.basis chains older equalities parting) values history.founded = constant at as_before anew_
  have full : Full (Full.of (E.snoc (.init_quot placed.same))) := Full.is sane
  have self : was.Within was := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
  have reads : Reads pattern.names.length _ words constant was (world.basis chains older equalities parting) values := ⟨as_before, fun id declared apart known => anew_ id declared apart known full⟩
  have said := Pattern.Fits.right sane' rests.shut (rests.all_stand self history reads (grew.typed full rests self reads)) fits right
  -- they name the ground alone, whose words are those of the smaller environment
  have names : pattern.Names (world.ground chains older equalities) := judged.names.wider fun id known => by
    obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp known
    exact (World.only_declared.mp known).1
  have same : (pattern.text M).map pre.sigs = pattern.text (words.but constant) := (Pattern.text_same (M' := words.but constant) right.said names {
    constant := fun id is {_} levels => (alike.constant id trivial levels).trans ((constant_is id (fun ⟨one, among, inside⟩ => divided.apart one among id inside is) levels).symm.trans (as_before id (.inl is) levels).symm)
    number := fun count {_} => (alike.number count).trans (number_is count).symm
    text := fun value {_} => (alike.text value).trans (text_is value).symm
    projection := fun id _ field {_ _} e => (alike.projection id trivial field e).trans (by show _ = words.projection id field _; rw [projection_is]) }).is rfl rfl
  obtain ⟨constants, number, text⟩ := formed.words_built linked less (ℓ := pattern.names.length)
  exact Branching.Text.Right.lowers pre placed.sane sane' (Pattern.text_built constants number text (formed.part fun _ _ {_ _} _ => rfl)) (same ▸ said)
#print axioms Pattern.Judged.right
end Language.Kernel
