p='knot/making_all.lean'; t=open(p).read()
a=t.index("theorem making_goes")
t=t[:a]+'''/-- What the recursors of a block share before anything is bound: the variables given for the types of its containers, and what stands for each. -/
def sharing_from (block : Block) (levels : List Level) (anywhere : Bool) (news : List Int) (adds : List StandIn) : Making where
  level := motive_level anywhere
  types := (block.families.map fun family => .constant family.id levels) ++ news.map .free
  cases := block.families.map (·.standing levels) ++ adds.map (·.cases.map .free)
  containers := adds.flatMap (·.containers)
  parameters := []
  motives := []
  minors := []
/-- The block whose types and cases say what stands for the types of the block. -/
def WrittenBlock.stood (plain : WrittenBlock) (standing : List Term) : WrittenBlock := plain.turned (plain.given · standing)
/-- What `making` gives, as the objects hold it. -/
structure AllMade (world : World) (own : Nat → Bool) (before : State) (block : Block) (levels : List Level) (names : List String) (plain : WrittenBlock) (nested : List Term) (counts : List Nat) (anywhere : Bool) (found : List (List CaseFound))
    (types : List Term) (s : Site) (m : Making) (news : List Int) (adds : List StandIn) (made : List (List (Term × Minor))) (C R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (standing : List Value) (keys : List Int) (values slots : List Value) (objects : List Object) : Prop where
  shared : before.globals = s.shared
  outside : ∀ address object, own address = true → before.objects[address]? = some object → (address, object) ∈ s.outside
  stands : Beside world types s (filling C R T p fields standing keys values slots) objects
  sees : Sees (hide own before.objects) ((s.fills C R T p).seen objects)
  count : news.length = nested.length ∧ adds.length = nested.length
  bound : ∃ types1 types2 types3 types4, Chained [] (Supposes ((plain.types.drop block.families.length).map (·.type))) news types1 ∧ Later (typedBy types1) (typedBy types2) ∧
    Chained types2 (StoodIn news nested ((plain.stood (sharing_from block levels anywhere news adds).types).types.drop block.families.length)) adds types3 ∧ Later (typedBy types3) (typedBy types4) ∧
    BindersMade world types4 (sharing_from block levels anywhere news adds) (plain.stood (sharing_from block levels anywhere news adds).types) counts (motive_level anywhere) found m.parameters m.motives made types
  is : m = { sharing_from block levels anywhere news adds with parameters := m.parameters, motives := m.motives }
  shares : Shares world types s m (plain.stood m.types) counts anywhere ((s.fills C R T p).seen objects) fields
  shares_cases : SharesCases world types m (plain.stood m.types) found ((s.fills C R T p).seen objects) fields
  cases : ∃ D, fields.lookup "cases" = some D ∧ Each ((s.fills C R T p).seen objects) (Each ((s.fills C R T p).seen objects) (MinorHeld ((s.fills C R T p).seen objects))) made D
  names : ∃ l, fields.lookup "levels" = some l ∧ Items ((s.fills C R T p).seen objects) ((recursor_levels anywhere names).map .text) l
  containers : fields.lookup "turned" = some (.object T) ∧ MapOf "map<int, Turned>" objects keys values T p ∧ Turnings ((s.fills C R T p).seen objects) m.containers keys values
  ids : ∃ i, fields.lookup "ids" = some i
theorem making_goes {depth : Nat} (less : Below world depth) {own : Nat → Bool} {e : Value} {f : Nat} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {first : WrittenType} {state : State}
    (ready : Ready world own e state.globals state.objects) (given : FactsGiven (hide own state.objects) block levels names plain nested counts anywhere found f) (apart : block.Apart) (first_is : plain.types[0]? = some first) (long : plain.types.length = block.families.length + nested.length)
    (constants_fit : ∀ family ∈ block.families, Fit world [] 0 (.constant family.id levels)) (standing_fit : ∀ family ∈ block.families, ∀ case ∈ family.cases, Fit world [] 0 (.constant case.id levels)) (headers_fit : ∀ type ∈ plain.types, Fit world [] 0 type.type) (cases_fit : ∀ type ∈ plain.types, ∀ case ∈ type.cases, Fit world [] 0 case) :
    Calls (checking depth) (key% "making (Environment, InductiveFacts) -> Making") [e, .object f] state (Right fun value after => ∃ types s m news adds made C R T p fields standing keys values slots objects', value = .object R ∧ after = { state with objects := objects' } ∧
      AllMade world own state block levels names plain nested counts anywhere found types s m news adds made C R T p fields standing keys values slots objects') := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨says, facts, D, l, T, K, c, d, i, g, h, f_there, D_is, K_is, c_is, d_is, i_is, any_is, g_is, h_is, D_there, named, families, constants, writes, nesteds, counted, fielded, recursed⟩ := given
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => block_starts ?_
  refine statement_first (declared_shared (f := f) (by reads) (by exact hide_sees f_there (by nofun)) D_is ?_)
  refine statement_next (levels_shared (f := f) (D := D) (by easily) (by reads) (by reads) (by exact hide_sees f_there (by nofun)) any_is (by exact hide_sees D_there (by nofun)) (by rfl) ready.old named fun more1 lv levelled => ?_)
  obtain ⟨T', families_, rfl, families_there, families_long, -⟩ := id families
  have sees1 : Sees (hide own objects) (hide own (objects ++ more1)) := hide_grows ready.old more1
  refine statement_next (written_shared (D := D) (by reads) (by exact hide_sees (sees1 D_there (by nofun)) (by nofun)) (by rfl) (by exact hide_sees (sees1 families_there (by nofun)) (by nofun)) ?_)
  refine statement_next (checker_shared (e := e) (lv := lv) (by easily) (by reads) (by reads) (by exact ready.more more1) (by exact levelled) fun s objects2 sees2 h2 shares outside => ?_)
  have to2 := Sees.then sees1 sees2
  refine statement_next (types_shared (f := f) (written := families_.length) (constants := block.families.map fun family => .constant family.id levels) (plain := plain) (by easily) h2 (by reads) (by reads) (by reads) (to2 f_there (by nofun)) K_is (constants.seen to2) c_is (writes.seen to2) (by omega) headers_fit
    fun types3 objects3 t items news since3 h3 t_there standing3 news_long supposed vary => ?_)
  have to3 := Sees.then to2 since3.sees
  have given_fits : ∀ type ∈ (block.families.map fun family => Term.constant family.id levels) ++ news.map .free, Fit world types3 0 type := by
    intro type among
    rcases List.mem_append.mp among with among | among
    · obtain ⟨family, inside, rfl⟩ := List.mem_map.mp among
      exact (constants_fit family inside).anywhere _
    · obtain ⟨id, inside, rfl⟩ := List.mem_map.mp among
      obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨-, type, -, known⟩ := (Supposes.known supposed).2 place id at_
      exact ⟨type, known⟩
  refine statement_next (block_shared (f := f) (t := .object t) (plain := plain) (by easily) h3 (by reads) (by reads) (to3 f_there (by nofun)) c_is (writes.seen to3) standing3 (Fit.all_closed given_fits) (by simp; omega) fun types4 objects4 b since4 h4 writes4 => ?_)
  have to4 := Sees.then to3 since4.sees
  refine statement_next (record_shared (F := .object f) (c := .object s.checker) (lv := lv) (b := b) (t := .object t) (by easily) h4 (by reads) (by reads) (by reads) (by reads) (by reads) fun more5 R T p C0 P Q D0 I h5 map5 sees5 => ?_)
  have to5 := Sees.then to4 sees5
  refine statement_next (cases_closure (D := .object D) (F := .object f) (by reads) (by reads) fun closure closure_is => ?_)
  refine statement_next (standing_shared (D := D) (f := f) (levels := levels) (by easily) h5 map5 (by reads) (by reads) (by subst closure_is; reads) (says.seen to5) apart (to5 f_there (by nofun)) K_is (constants.seen to5) (to5 D_there (by nofun)) (families.seen to5 fun _ _ is => is.seen to5)
    fun types6 objects6 C standing6 fit6 later6 sees6 h6 map6 rows6 => ?_)
  have to6 := Sees.then to5 sees6
  have from3 := Sees.then (Sees.then since4.sees sees5) sees6
  have given_fits6 := fun type among => fit6 (since4.fits (given_fits type among))
  refine statement_next (containers_filled (block := plain.stood ((block.families.map fun family => .constant family.id levels) ++ news.map .free)) (news := news) (nested := nested) (base := block.families.map (·.standing levels)) (written := families_.length) (F := f) (t := t) (b := b) (keys := []) (values := []) (slots := []) depth (by easily) (by rfl) (by rfl) h6
    ⟨by reads, by reads, by reads, by reads, by reads, by reads⟩ (to6 f_there (by nofun)) d_is (nesteds.seen to6) (writes4.seen (Sees.then sees5 sees6)) (from3 t_there (by nofun)) (fun place key at_ => by
      obtain ⟨item, item_is, varies⟩ := vary place key at_
      exact ⟨item, by simpa [families_long] using item_is, varies.seen from3⟩) (by omega) (by simp [WrittenBlock.stood, WrittenBlock.turned]; omega) (fun type among case inside => by
      sorry) map6 ⟨by simp, by simp⟩ rows6
    fun locals7 types7 objects7 fields7 adds standing7 keys7 values7 slots7 since7 fields_same h7 knows7 stood adds_long map7 turnings7 rows7 => ?_)
  have to7 := Sees.then to6 since7.sees
  trace_state
  sorry
end Language.Kernel
'''
open(p,'w').write(t)
