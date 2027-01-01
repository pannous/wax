/- What a part of an atom is, and what a case of one holds: the ground the typed functions stand on. -/
import grounds
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {s two : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {signed : String → Signature → Prop} {kept : List (String × Ty)}
/-- What the environment is asked by default: whether something is assumed. -/
abbrev given_key : String := key% "λ (fn λ, text, Term) -> bool"
theorem Items.texts {L : Lexicon} {atom : String → Value → Prop} {seen : List Object} {names : List String} {value : Value} (h : Items seen (names.map .text) value) : Is L atom seen (.list .text) value := by
  obtain ⟨list, rfl, there⟩ := h
  refine .list there fun item among => ?_
  obtain ⟨name, _, rfl⟩ := List.mem_map.mp among; exact .text name
/-- What a function reads of an atom is of the part's type. -/
theorem part_typed (given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩) {name field : String} {of : Ty} {value part : Value} {locals : List (String × Value)} {world' : Host.World} (h : s.Good beside globals objects) (is : PartOf name field of)
    (atom : AtomOf s (hide (s.own beside) objects) name value) (reads : (State.mk locals globals objects world').part field value = some part) :
    Is (lexicon signed kept) (AtomOf s (hide (s.own beside) objects)) (hide (s.own beside) objects) of part := by
  have sees : Sees (hide (s.own beside) objects) objects := hide_sees
  cases is with
  | shape | loose | hash | free | open_ =>
    obtain ⟨_, held⟩ := atom.term_is
    obtain ⟨address, shape, hash, rfl, there, shaped⟩ := Held.is.mp held
    rw [part_is (sees there (by nofun)) _ _ rfl] at reads
    simp [List.lookup, Term.object] at reads; subst reads
    first | exact .atom (.shape shaped) | exact .int _ | exact .truth _
  | binder | domain | variable_ =>
    obtain ⟨_, address, binder, x, y, rfl, there, hx, hy⟩ := atom.local_is
    rw [part_is (sees there (by nofun)) _ _ rfl] at reads
    simp [List.lookup] at reads; subst reads
    first | exact .text _ | exact .atom (.term hx) | exact .atom (.term hy.held)
  | environment | levels =>
    obtain ⟨address, list, fields, _, _, _, rfl, there, environment, levels, names, hypotheses, among⟩ := atom.checker_is
    rw [part_is (sees there (by nofun)) _ _ rfl] at reads
    first
      | rw [environment] at reads; cases reads; exact .atom .environment
      | rw [levels] at reads; cases reads; exact names.texts
  | literal among =>
    obtain ⟨address, _, _, _, _, _, rfl, there, each⟩ := atom.literals_is
    rw [part_is (sees there (by nofun)) _ _ rfl] at reads
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    have held : ∃ term, Held (hide (s.own beside) objects) term part := by
      rcases among with rfl | rfl | rfl | rfl | rfl <;> simp [List.lookup] at reads <;> subst reads <;> exact each _ (by simp)
    exact .atom (.term held.choose_spec)
  | number among =>
    obtain ⟨_, _, _, rfl, is⟩ := atom.numbers_is
    obtain ⟨_, says⟩ := h.numbers is
    obtain ⟨address, fields, shortcuts, truth, equality, same, there, a, b, c, d, e, -, -, f, g⟩ := says
    cases same
    have shows : Shows s.r.counts (hide (s.own beside) objects) objects := ⟨sees, fun one member => ((h.enrolled.facts .counts).2 one member).1⟩
    rw [part_is (there _ shows) _ _ rfl] at reads
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    have held : ∃ term, Held (hide (s.own beside) objects) term part := by
      have found {name : String} {term : Term} (is : Reads (hide (s.own beside) objects) fields name term) (reads : fields.lookup name = some part) : ∃ term, Held (hide (s.own beside) objects) term part :=
        let ⟨value, at_, held⟩ := is; ⟨term, by cases at_.symm.trans reads; exact held⟩
      rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact found a reads
      · exact found b reads
      · exact found c reads
      · exact found f reads
      · exact found d reads
      · exact found e reads
      · exact found g.1 reads
    exact .atom (.term held.choose_spec)
  | literals | numbers | integers | given | core =>
    cases atom.environment_is
    obtain ⟨fields, there, says⟩ := h.enrolled.facts .record
    replace there : (State.mk locals globals objects world').objects[s.r.record]? = some (.record "Environment" fields) := there
    rw [part_is there _ _ rfl] at reads
    rw [Setting.seen_is]
    obtain ⟨literals, numbers, quotients, literals_is, numbers_is, -, literal, number, -, integers, integers_is, some_, splits, -⟩ := says.speaks
    first
      | rw [literals_is] at reads; cases reads
        rcases literal with ⟨rfl, -⟩ | ⟨address, text, truth, _, yes, no, b, y, n, t, rfl, there, hb, hy, hn, -, -, ht, -, _, _, hs, -⟩
        · exact .missing
        · exact .present (.atom (.literals there (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro value (rfl | rfl | rfl | rfl | rfl) <;> first | exact ⟨_, hs⟩ | exact ⟨_, hb⟩ | exact ⟨_, ht⟩ | exact ⟨_, hy⟩ | exact ⟨_, hn⟩)))
      | rw [numbers_is] at reads; cases reads
        rcases says.rolled with ⟨none_, -⟩ | ⟨_, _, _, _, at_, is, -⟩
        · cases numbers_is.symm.trans none_; exact .missing
        · cases numbers_is.symm.trans at_; exact .present (.atom (.numbers is))
      | rw [integers_is] at reads; cases reads
        rcases some_ with ⟨rfl, -⟩ | ⟨address, rfl⟩
        · exact .missing
        · obtain ⟨type, natural, negative, sum, minus, above, _, _, there, each, -⟩ := splits _ rfl
          have typed : ∀ value ∈ [type, natural, negative, sum, minus, above], Is (lexicon signed kept) (AtomOf s ((s.r.with (beside ++ s.r.beside)).seen objects)) ((s.r.with (beside ++ s.r.beside)).seen objects) tTerm value := fun value among => let ⟨_, held⟩ := each value among; .atom (.term held)
          refine .present (.record (fun field => (List.lookup field [("type", type), ("natural", natural), ("negative", negative), ("sum", sum), ("minus", minus), ("not_above", above)]).getD .nothing) there rfl ?_ ?_)
          all_goals
            intro field of among
            simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
            rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact typed _ (by simp [List.lookup])
      | rw [says.given] at reads; cases reads
        exact .function (fun _ => .any) given_signed (by nofun) (by nofun)
      | rw [says.core] at reads; cases reads; exact .atom .core
theorem builds_typed {L : Lexicon} {word name : String} {types : List Ty} {parts : List Value} (is : BuildsOf word types name) (each : Typing.Each (Is L (AtomOf s objects) objects) types parts) : AtomOf s objects name (.case word parts) := by
  cases is with
  | parameter => obtain ⟨⟩ | ⟨one, ⟨⟩⟩ := each; cases one; exact .level (.parameter _)
  | zero => cases each; exact .level .zero
  | successor => obtain ⟨⟩ | ⟨one, ⟨⟩⟩ := each; cases one with | atom one => obtain ⟨level, rfl⟩ := one.level_is; exact .level (.successor level)
  | defined | theorem_ => obtain ⟨⟩ | ⟨one, ⟨⟩⟩ := each; cases one with | atom one => obtain ⟨_, held⟩ := one.term_is; exact .kind (by simp) held
  | shortcut one => cases each; exact .shortcut one
  | fixed apart => cases each; exact .fixed apart
theorem Shortcut.named_once {one other : Shortcut} (is : one.named = other.named) : one = other := by cases one <;> cases other <;> first | rfl | (simp [Shortcut.named] at is)
theorem splits_typed {L : Lexicon} {word name : String} {types : List Ty} {parts : List Value} (is : SplitsOf name word types) (atom : AtomOf s objects name (.case word parts)) : Typing.Each (Is L (AtomOf s objects) objects) types parts := by
  cases is with
  | constant | pi | lambda | letIn | apply | free | projection =>
    generalize whole : Value.case _ parts = value at atom
    obtain ⟨term, shaped⟩ := atom.shape_is
    subst whole
    cases term <;> simp [Shaped] at shaped
    first
      | obtain ⟨name, list, rfl, there⟩ := shaped
        refine .cons (.text _) (.cons (.list there fun item among => ?_) (.cons (.int _) .nil))
        obtain ⟨level, _, rfl⟩ := List.mem_map.mp among; exact .atom (.level level)
      | obtain ⟨binder, x, y, z, rfl, hx, hy, hz⟩ := shaped
        exact .cons (.text _) (.cons (.atom (.term hx)) (.cons (.atom (.term hy)) (.cons (.atom (.term hz)) .nil)))
      | obtain ⟨x, y, rfl, named, hy⟩ := shaped
        exact .cons (.atom (.owner named)) (.cons (.int _) (.cons (.atom (.term hy)) .nil))
      | obtain ⟨binder, x, y, rfl, hx, hy⟩ := shaped
        exact .cons (.text _) (.cons (.atom (.term hx)) (.cons (.atom (.term hy)) .nil))
      | obtain ⟨x, y, rfl, hx, hy⟩ := shaped
        exact .cons (.atom (.term hx)) (.cons (.atom (.term hy)) .nil)
      | subst shaped; exact .cons (.int _) .nil
  | shortcut one =>
    generalize whole : Value.case _ parts = value at atom
    obtain ⟨_, rfl⟩ := atom.shortcut_is; obtain ⟨-, rfl⟩ := Value.case.inj whole; exact .nil
theorem words_typed {name : String} {words : List String} {value : Value} (is : WordsOf name words) (atom : AtomOf s objects name value) : ∃ word ∈ words, ∃ parts, value = .case word parts := by
  cases is; obtain ⟨one, rfl⟩ := atom.shortcut_is; exact ⟨_, List.mem_map_of_mem (by cases one <;> simp), _, rfl⟩

/-- The ground of the functions that make statements: the world and its environment. -/
def ground (signed : String → Signature → Prop) (kept : List (String × Ty)) (given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩) (apart : ∀ key of, (key, of) ∈ kept → ∀ other ∈ ground_keys, other ≠ key) : Ground (lexicon signed kept) Setting where
  grows := Setting.Grows
  own s := s.r.own
  atom s name objects value := AtomOf s objects name value
  good s beside globals objects := s.Good beside globals objects
  still _ := .same
  grown := .then
  later grows sees is := is.later grows.toFollows sees
  low good own := good.inside own
  there good among := (good.listing.2 _ (List.mem_append_left _ among)).1
  more more good := good.more more
  apart := fun {s before one beside globals objects} good => by
    have good := Setting.Good.perm good (List.perm_middle (a := one) (l₁ := before) (l₂ := beside))
    have fresh := (List.nodup_cons.mp good.listing.1).1
    have none_ : one.1 ∉ (before ++ beside).map (·.1) ∧ one.1 ∉ s.r.beside.map (·.1) := by
      replace fresh : one.1 ∉ ((before ++ beside) ++ s.r.beside).map (·.1) := fresh
      rw [List.map_append, List.mem_append, not_or] at fresh; exact fresh
    refine ⟨Bool.eq_false_iff.mpr fun own => ?_, Bool.eq_false_iff.mpr fun is => ?_⟩
    · obtain ⟨p, among⟩ := Roll.own_is.mp own
      by_cases other : p = .beside
      · subst other; exact none_.2 among
      · exact good.apart one (.head _) p other among
    · simp only [List.any_eq_true, beq_iff_eq] at is
      obtain ⟨other, among, same⟩ := is
      exact none_.1 (List.mem_map.mpr ⟨other, among, same⟩)
  opens items good := (good.opened (.list items) (by nofun)).perm List.perm_middle.symm
  changes items' good := ((good.perm List.perm_middle).changed (.list items') (by nofun)).perm List.perm_middle.symm
  fewer := fun {s before between beside globals objects} good => (Setting.Good.perm (others := between ++ (before ++ beside)) good (by simpa using (List.perm_append_comm (l₁ := before) (l₂ := between)).append_right beside)).fewer
  turns good := good.perm List.perm_middle.symm
  shares among good := good.shares (apart _ _ among)
  part good is atom reads := part_typed given_signed good is atom (reads [] {})
  builds is each := builds_typed is each
  splits is atom := splits_typed is atom
  words is atom := words_typed is atom
rests_on ground
end Language.Kernel
