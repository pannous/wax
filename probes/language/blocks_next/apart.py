"""The environment's own places stand outside a check, and a world grows by a block: one change over the drafts."""
import re
from pathlib import Path
K = Path(__file__).parent / "knot"
def change(name, *pairs):
    file = K / f"{name}.lean"; text = file.read_text()
    for old, new, *count in pairs:
        n = count[0] if count else 1
        assert text.count(old) == n, (name, text.count(old), old[:90])
        text = text.replace(old, new)
    file.write_text(text)

change("checking",
 ("  beside : List Nat := []\n", "  beside : List Nat := []\n  /-- what stands outside the check, each as it is: the environment's own places -/\n  outside : List (Nat × Object) := []\n"),
 ("| none => []) ++ s.beside", "| none => []) ++ (s.outside.map (·.1) ++ s.beside)"),
 ("def Naming : Prop := match s.named with | none => True | some (map, places) => ∃ keys values, MapOf \"map<int, bool>\" objects keys values map places\n",
  "/-- What the checker names for a while, and what stands outside. -/\ndef Naming : Prop := (match s.named with | none => True | some (map, places) => ∃ keys values, MapOf \"map<int, bool>\" objects keys values map places) ∧ ∀ one ∈ s.outside, objects[one.1]? = some one.2\n"),
 ("""  unfold Naming at h ⊢
  unfold Site.naming at same; unfold Site.maps at out
  split at h
  · trivial
  · next map places is =>
    rw [is] at same out
    obtain ⟨keys, values, mapped⟩ := h
""", """  unfold Naming at h ⊢
  unfold Site.naming at same; unfold Site.maps at out
  obtain ⟨h, outside⟩ := h
  refine ⟨?_, fun one among => (same _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among)))).trans (outside one among)⟩
  split at h
  · trivial
  · next map places is =>
    rw [is] at same out
    obtain ⟨keys, values, mapped⟩ := h
"""),
)

TELLS_OLD = (K / "tells.lean").read_text()
start = TELLS_OLD.index("/-- The environment's log holds the world's declarations"); end = TELLS_OLD.index("theorem Kinded.seen")
TELLS = '''/-! ### An environment beside a check -/

/-- The objects seen are these, and those of the roll stand as it says. -/
structure Shows (roll : List (Nat × Object)) (seen objects : List Object) : Prop where
  sees : Sees seen objects
  roll : ∀ one ∈ roll, objects[one.1]? = some one.2
theorem Shows.before {roll : List (Nat × Object)} {seen others objects : List Object} (h : Shows roll others objects) (sees : Sees seen others) : Shows roll seen objects := ⟨sees.then h.sees, h.roll⟩
/-- The places that are owned, each with what is there. -/
def rolled (own : Nat → Bool) (objects : List Object) : List (Nat × Object) := ((List.range objects.length).filter own).map fun address => (address, objects[address]?.getD .hidden)
theorem rolled_has {own : Nat → Bool} {objects : List Object} {address : Nat} {object : Object} (is : own address = true) (there : objects[address]? = some object) : (address, object) ∈ rolled own objects :=
  List.mem_map.mpr ⟨address, List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp there).1, is⟩, by simp [there]⟩
theorem rolled_is {own : Nat → Bool} {objects : List Object} {one : Nat × Object} (h : one ∈ rolled own objects) : own one.1 = true ∧ objects[one.1]? = some one.2 := by
  obtain ⟨address, among, rfl⟩ := List.mem_map.mp h
  obtain ⟨low, is⟩ := List.mem_filter.mp among
  exact ⟨is, by simp [List.mem_range.mp low]⟩
theorem rolled_apart {own : Nat → Bool} {objects : List Object} : ((rolled own objects).map (·.1)).Nodup := by
  simp only [rolled, List.map_map, Function.comp_def, List.map_id']
  exact List.nodup_range.filter _
theorem rolled_more {own : Nat → Bool} {objects : List Object} (old : ∀ address, own address = true → address < objects.length) (more : List Object) : rolled own (objects ++ more) = rolled own objects := by
  have none_ : ((List.range more.length).map (objects.length + ·)).filter own = [] := List.filter_eq_nil_iff.mpr fun address among is => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp among; have := old _ is; omega
  simp only [rolled, List.length_append, List.range_add, List.filter_append, none_, List.append_nil]
  exact List.map_congr_left fun address among => by rw [List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp among).1)]
theorem rolled_none {objects : List Object} : rolled (fun _ => false) objects = [] := by simp [rolled]
theorem hide_none {objects : List Object} : hide (fun _ => false) objects = objects := by
  refine List.ext_getElem? fun place => ?_
  simp only [hide, List.getElem?_mapIdx]; cases objects[place]? <;> rfl
theorem Shows.rolled {own : Nat → Bool} {objects : List Object} : Shows (rolled own objects) (hide own objects) objects := ⟨hide_sees, fun _ among => (rolled_is among).2⟩
/-- The environment's log holds the world's declarations, each at its id. One taken back stays there as an assumption that names nothing. The environment, its log and its map stand among these objects or on the roll. -/
def Tells (world : World) (roll : List (Nat × Object)) (seen : List Object) (environment : Value) : Prop := ∃ address fields log items, environment = .object address ∧ (∀ objects, Shows roll seen objects → objects[address]? = some (.record "Environment" fields)) ∧
  fields.lookup "log" = some (.object log) ∧ (∀ objects, Shows roll seen objects → objects[log]? = some (.list items)) ∧
  (∀ (id : Int) value, 0 < id → items[(id - 1).toNat]? = some value → ∃ declared, world.declared id = some declared ∧ Declares seen declared value ∧ Founds world seen id value) ∧ Speaks world seen fields ∧
  ∃ map keys values places, fields.lookup "taken_back" = some (.object map) ∧ ∀ objects, Shows roll seen objects → MapOf "map<int, bool>" objects keys values map places

'''
(K / "tells.lean").write_text(TELLS_OLD[:start] + TELLS + TELLS_OLD[end:])
change("tells",
 ("theorem Tells.seen {world : World} {objects others : List Object} {environment : Value} (sees : Sees objects others) (h : Tells world objects environment) : Tells world others environment := by\n",
  "theorem Tells.seen {world : World} {roll : List (Nat × Object)} {objects others : List Object} {environment : Value} (sees : Sees objects others) (h : Tells world roll objects environment) : Tells world roll others environment := by\n"),
 ("log_is, listed, each, speaks, map, keys, values, places, map_is, a, b, c, ⟨slots, all, d⟩, rest⟩ := h\n", "log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h\n"),
 ("rfl, sees there (by nofun), log_is, sees listed (by nofun), fun id value", "rfl, fun _ shows => there _ (shows.before sees), log_is, fun _ shows => listed _ (shows.before sees), fun id value"),
 ("    map, keys, values, places, map_is, sees a (by nofun), sees b (by nofun), sees c (by nofun), ⟨slots, all, sees d (by nofun)⟩, rest⟩\n", "    map, keys, values, places, map_is, fun _ shows => mapped _ (shows.before sees)⟩\n"),
 ("(id : Int) {seen : List Object} (state : State) (sees : Sees seen state.objects) (h : Tells world seen environment)", "(id : Int) {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment)", 2),
 ("  have there := sees there (by nofun)\n  have listed := sees listed (by nofun)\n  have mapped := mapped.seen sees\n", "  have there := there _ shows\n  have listed := listed _ shows\n  have mapped := mapped _ shows\n"),
 ("(declared_at_founds depth id state sees h)", "(declared_at_founds depth id state shows h)"),
 ("{levels : List Level} {seen : List Object} (state : State) (sees : Sees seen state.objects) (h : Tells world seen environment)", "{levels : List Level} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment)"),
 (":= hx.sight sees\n  refine Calls.right (function := function% \"declaration_of", ":= hx.sight shows.sees\n  refine Calls.right (function := function% \"declaration_of"),
 ("onward declared_at_is depth id _ (by exact sees) h", "onward declared_at_is depth id _ (by exact shows) h"),
)
change("standing",
 ("  tells : Tells world (s.seen objects) s.environment\n", "  tells : Tells world s.outside (s.seen objects) s.environment\n"),
 ("/-- New objects beside leave all as it stands. -/\n", "theorem Stands.shows (h : Stands world types s objects) : Shows s.outside (s.seen objects) objects := ⟨hide_sees, h.checking.naming.2⟩\n/-- New objects beside leave all as it stands. -/\n"),
)
change("beside",
 ("    show match s.named with | none => True | some (map, held) => ∃ keys values, MapOf \"map<int, bool>\" after keys values map held\n", "    refine ⟨?_, fun one among => (same one.1 ((s.with []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among))))).trans (naming.2 one among)⟩\n    show match s.named with | none => True | some (map, held) => ∃ keys values, MapOf \"map<int, bool>\" after keys values map held\n"),
 ("      obtain ⟨keys, values, mapped⟩ := naming\n      exact ⟨keys, values, maps_ mapped", "      obtain ⟨⟨keys, values, mapped⟩, -⟩ := naming\n      exact ⟨keys, values, maps_ mapped"),
 ("      · have naming := checking.naming\n        unfold Naming at naming\n        split at naming\n", "      · have naming := checking.naming.1\n        split at naming\n"),
 ("    unfold Naming at naming ⊢\n    split at naming\n    · trivial\n", "    unfold Naming at naming ⊢\n    refine ⟨?_, fun one among => (List.getElem?_set_ne fun same => apart one.1 ((s.with []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among)))) (by simp [same])).trans (naming.2 one among)⟩\n    replace naming := naming.1\n    split at naming\n    · trivial\n"),
)
change("computing",
 ("  obtain ⟨keys, values, mapped⟩ := naming\n", "  obtain ⟨⟨keys, values, mapped⟩, outside⟩ := naming\n"),
 ("among places ++ s.beside := by", "among places ++ (s.outside.map (·.1) ++ s.beside) := by"),
 ("    · simp only [Naming, names]; exact ⟨keys', values', mapped'⟩\n", """    · simp only [Naming, names]
      refine ⟨⟨keys', values', mapped'⟩, fun one among => (grown.same one.1 ?_ ?_).trans (outside one among)⟩
      · exact (List.getElem?_eq_some_iff.mp (outside one among)).1
      · have := h.checking.apart
        rw [Site.owned, at_, ← List.append_assoc, List.nodup_append] at this
        intro is
        have all := h.checking.apart
        simp only [Site.owned, at_] at all
        have all := (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp all).2).2).2).2.1
        exact (List.nodup_append.mp all).2.2 _ is _ (List.mem_append_left _ (List.mem_map_of_mem among)) rfl
"""),
 ("(by exact hide_sees) since2.stands.tells", "(by exact since2.stands.shows) since2.stands.tells"),
)
change("stating",
 ("(by exact hide_sees) h.tells hx", "(by exact h.shows) h.tells hx"),
 ("    obtain ⟨keys, values, mapped⟩ := naming\n", "    obtain ⟨⟨keys, values, mapped⟩, -⟩ := naming\n"),
)
for name in ["concluding", "firing", "opening", "texting"]:
    change(name, ("(hide_sees environment (by nofun))", "(environment _ h.shows)"))
change("making", ("(hide_sees environment (by nofun))", "(environment _ since1.stands.shows)"))
change("spelling", ("(hide_sees environment (by nofun))", "(environment _ since4.stands.shows)"))
change("shortcuts", ("(hide_sees environment (by nofun))", "(environment _ h.shows)"), ("(tells : Tells world (s.seen state.objects) environment)", "(tells : Tells world s.outside (s.seen state.objects) environment)"))
ROLLED = "{roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment)"
PLAIN = "{seen : List Object} (state : State) (sees : Sees seen state.objects) (h : Tells world seen environment)"
change("projecting", (PLAIN, ROLLED, 2),
 ("onward constant_id_of _ (by exact sees) hx", "onward constant_id_of _ (by exact shows.sees) hx"),
 ("onward declared_at_founds depth term.id _ (by exact sees) h", "onward declared_at_founds depth term.id _ (by exact shows) h"),
 ("part_is (sees there (by nofun)), List.lookup]\n  obtain ⟨name_", "part_is (shows.sees there (by nofun)), List.lookup]\n  obtain ⟨name_"),
 ("  onward inductive_facts_is depth _ (by exact sees) h constant\n", "  onward inductive_facts_is depth _ (by exact shows) h constant\n"),
 ("  obtain ⟨levels_, constant⟩ := Named.is.mp hx\n  onward inductive_facts_is", "  have sees := shows.sees\n  obtain ⟨levels_, constant⟩ := Named.is.mp hx\n  onward inductive_facts_is"),
 ("depth _ (by exact hide_sees) h.tells named", "depth _ (by exact h.shows) h.tells named"))
change("expanding", (PLAIN, ROLLED),
 ("  onward inductive_facts_is depth _ (by exact sees) h held\n", "  have sees := shows.sees\n  onward inductive_facts_is depth _ (by exact shows) h held\n"),
 ("whole _ (by exact hide_sees) h.tells constant", "whole _ (by exact h.shows) h.tells constant"))
change("eliminated", ("(by exact hide_sees) h.tells", "(by exact h.shows) h.tells"))
change("equating", ("(by exact hide_sees) h.tells", "(by exact h.shows) h.tells", 3), ("(by exact hide_sees) since2.stands.tells", "(by exact since2.stands.shows) since2.stands.tells"))
change("fielding", ("(by exact hide_sees) since1.stands.tells", "(by exact since1.stands.shows) since1.stands.tells"))
change("nesting", ("(by exact hide_sees) h.stands.tells", "(by exact h.stands.shows) h.stands.tells"))
change("undone", ("(by exact hide_sees) h.stands.tells", "(by exact h.stands.shows) h.stands.tells", 3))

# a world grows by a declaration and its block
change("growing",
 ("/-- The world with this declaration at this id. -/\ndef World.with (world : World) (id : Int) (declared : Declared) : World := { world with declared := fun other => if other = id then some declared else world.declared other }\n",
  "/-- The world with this declaration at this id, and the block it is declared in where it is a type's. -/\ndef World.with (world : World) (id : Int) (declared : Declared) (block : Option Block := none) : World :=\n  { world with declared := fun other => if other = id then some declared else world.declared other, block := match block with | none => world.block | some block => fun other => if other = id then some block else world.block other }\n"),
 ("def World.Free (world : World) (id : Int) (declared : Declared) : Prop := ∀ before, world.declared id = some before → before = ⟨declared.levels, declared.type, .postulate⟩\n",
  "def World.Free (world : World) (id : Int) (declared : Declared) : Prop := (∀ before, world.declared id = some before → before = ⟨declared.levels, declared.type, .postulate⟩) ∧ world.block id = none\n"),
 ("the id is free, or an assumption of the same levels and type has it. -/", "the id is free, or an assumption of the same levels and type has it, and no block of types. -/"),
 ("theorem World.with_here {id : Int} {declared : Declared} : (world.with id declared).declared", "variable {block : Option Block}\ntheorem World.with_here {id : Int} {declared : Declared} : (world.with id declared block).declared"),
 ("(apart : other ≠ id) : (world.with id declared).declared other = world.declared other := by simp [World.with, apart]\n",
  "(apart : other ≠ id) : (world.with id declared block).declared other = world.declared other := by simp [World.with, apart]\ntheorem World.with_block {id : Int} {declared : Declared} {block : Block} : (world.with id declared (some block)).block id = some block := by simp [World.with]\ntheorem World.with_block_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared block).block other = world.block other := by cases block <;> simp [World.with, apart]\n/-- Whatever has a block is declared. -/\ntheorem World.with_blocks {id : Int} {declared : Declared} (blocks : ∀ other block, world.block other = some block → ∃ declared, world.declared other = some declared) : ∀ other block', (world.with id declared block).block other = some block' → ∃ now, (world.with id declared block).declared other = some now := by\n  intro other block' is\n  by_cases same : other = id\n  · exact ⟨_, same ▸ World.with_here⟩\n  · rw [with_block_apart same] at is; rw [with_apart same]; exact blocks _ _ is\n"),
 ("(free : world.Free id declared) : world.Within (world.with id declared) where", "(free : world.Free id declared) : world.Within (world.with id declared block) where"),
 ("have := free _ is\n", "have := free.1 _ is\n"),
 ("      exact ⟨kind, by rw [with_apart same, is], .inr rfl⟩\n  single := fun is => is\n" if False else "  single := fun is => is\n", "  single := by\n    intro other single is\n    by_cases same : other = id\n    · subst same; simp [World.single, free.2] at is\n    · simpa only [World.single, with_block_apart same] using is\n"),
)
change("tells", ("/-! ### An environment beside a check -/\n", "theorem Founds.apart {world : World} {seen : List Object} {id other : Int} {value : Value} {declared : Declared} {block : Option Block} (h : Founds world seen other value) (apart : other ≠ id) : Founds (world.with id declared block) seen other value :=\n  let ⟨address, name, levels, type, kind, is, there, each⟩ := h; ⟨address, name, levels, type, kind, is, there, fun facts same => let ⟨block, known, blocks⟩ := each facts same; ⟨block, by rw [World.with_block_apart apart]; exact known, blocks⟩⟩\n\n/-! ### An environment beside a check -/\n")) if False else None
ASSUMED = "∃ declared, world.declared other = some declared ∧ declared.kind = .postulate"
change("enrolled",
 ("/-- What stands in a part. An id that is promised is an assumption of the world. -/\n", "/-- The world only assumes what this id names, and has no block of types for it. -/\ndef World.Assumes (world : World) (id : Int) : Prop := ∃ declared, world.declared id = some declared ∧ declared.kind = .postulate ∧ world.block id = none\n/-- What stands in a part. An id that is promised is an assumption of the world. -/\n"),
 ("∀ id ∈ keys, ∃ declared, world.declared id = some declared ∧ declared.kind = .postulate\n", "∀ id ∈ keys, world.Assumes id\n"),
 ("      ∀ id declared, world.declared id = some declared → 0 < id ∧ id ≤ items.length\n", "      (∀ id declared, world.declared id = some declared → 0 < id ∧ id ≤ items.length) ∧ ∀ id block, world.block id = some block → ∃ declared, world.declared id = some declared\n"),
 (ASSUMED, "world.Assumes other"),
 ("    Fact (world.with id declared) seen objects r p := by", "    Fact (world.with id declared block) seen objects r p := by"),
 ("theorem Fact.with {p : Part} {id : Int} {declared : Declared}", "theorem Fact.with {p : Part} {id : Int} {declared : Declared} {block : Option Block}"),
 ("let ⟨before, known, assumed⟩ := all other among; ⟨before, by rw [World.with_apart (fun same => none (by rw [← same]; exact among)), known], assumed⟩⟩",
  "let ⟨before, known, assumed, blockless⟩ := all other among; have apart : other ≠ id := fun same => none (same ▸ among); ⟨before, by rw [World.with_apart apart, known], assumed, by rw [World.with_block_apart apart, blockless]⟩⟩"),
)
t = (K / "enrolled.lean").read_text(); a = t.index("/-- What the environment tells whoever asks. -/"); b = t.index("/-! ### Another declaration -/")
(K / "enrolled.lean").write_text(t[:a] + '''/-- What the environment tells whoever asks, its own places apart from all else. -/
theorem Enrolled.tells (h : Enrolled world r objects) : Tells world (rolled r.own objects) (r.seen objects) (.object r.record) := by
  have same : ∀ objects', Shows (rolled r.own objects) (r.seen objects) objects' → ∀ p, ∀ address ∈ r.places p, objects'[address]? = objects[address]? := fun objects' shows p address among => by
    have there := List.getElem?_eq_getElem (h.inside p address among)
    rw [there]; exact shows.roll _ (rolled_has (Roll.own_is.mpr ⟨p, among⟩) there)
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨items, listed, each, -⟩ := h.facts .log
  obtain ⟨keys, values, taken⟩ := h.facts .taken
  exact ⟨r.record, fields, r.log, items, rfl, fun _ shows => (same _ shows .record _ (by simp [Roll.places])).trans there, is.log, fun _ shows => (same _ shows .log _ (by simp [Roll.places])).trans listed, each, is.speaks,
    r.taken.1, keys, values, r.taken.2, is.taken, fun _ shows => MapHeld.still taken (same _ shows .taken)⟩

''' + t[b:])
change("enrolling",
 ("world.declared id = some declared ∧ declared.kind = .postulate)) := by", "world.declared id = some declared ∧ declared.kind = .postulate ∧ world.block id = none)) := by"),
 (ASSUMED, "world.Assumes other"),
 ("{state after : State} {id : Int} {declared : Declared} (h : Enrolled world r state.objects) (globals", "{state after : State} {id : Int} {declared : Declared} {block : Option Block} (h : Enrolled world r state.objects) (globals"),
 ("(log : Fact (world.with id declared) (r.seen state.objects) after.objects r .log) (free : Unpromised world r state.objects id) : Goes (world.with id declared) r state after", "(log : Fact (world.with id declared block) (r.seen state.objects) after.objects r .log) (free : Unpromised world r state.objects id) : Goes (world.with id declared block) r state after"),
 ("  obtain ⟨items', listed', -, all⟩ := h.facts .log\n", "  obtain ⟨items', listed', -, all, -⟩ := h.facts .log\n"),
 ("  obtain ⟨items', listed', each, all⟩ := h.facts .log\n", "  obtain ⟨items', listed', each, all, blocks⟩ := h.facts .log\n", 2),
 ("/-- A declaration written at the end of the log. -/\n", "/-- What an id has none of the world's declarations has no block. -/\ntheorem Enrolled.blockless {objects : List Object} {id : Int} (h : Enrolled world r objects) (none_ : world.declared id = none) : world.block id = none := by\n  obtain ⟨_, _, _, _, blocks⟩ := h.facts .log\n  cases is : world.block id\n  · rfl\n  · obtain ⟨_, known⟩ := blocks _ _ is; rw [none_] at known; cases known\n/-- A declaration written at the end of the log. -/\n"),
 ("{state after : State} {items : List Value} {declared : Declared} {value : Value}", "{state after : State} {items : List Value} {declared : Declared} {block : Option Block} {value : Value}"),
 ("(founds : Founds world (r.seen state.objects) (items.length + 1) value) (is : after = state.listed r.log (items ++ [value])) : Goes (world.with (items.length + 1) declared) r state after", "(founds : Founds (world.with (items.length + 1) declared block) (r.seen state.objects) (items.length + 1) value) (is : after = state.listed r.log (items ++ [value])) : Goes (world.with (items.length + 1) declared block) r state after"),
 ("fun id found high at_ => ?_, fun id found known => ?_⟩ ?_\n", "fun id found high at_ => ?_, fun id found known => ?_, World.with_blocks blocks⟩ ?_\n"),
 ("      exact ⟨before, by rw [World.with_apart last, known], says, founds⟩\n", "      exact ⟨before, by rw [World.with_apart last, known], says, founds.apart last⟩\n"),
 ("{id : Int} {declared before : Declared} {value : Value}", "{id : Int} {declared before : Declared} {block : Option Block} {value : Value}"),
 ("(founds : Founds world (r.seen state.objects) id value) (is : after = state.listed r.log (items.set (id - 1).toNat value)) : Goes (world.with id declared) r state after", "(founds : Founds (world.with id declared block) (r.seen state.objects) id value) (is : after = state.listed r.log (items.set (id - 1).toNat value)) : Goes (world.with id declared block) r state after"),
 ("fun other found high at_ => ?_, fun other found is => ?_⟩ free\n", "fun other found high at_ => ?_, fun other found is => ?_, World.with_blocks blocks⟩ free\n"),
 ("      exact ⟨before, by rw [World.with_apart same, known], says, founds⟩\n", "      exact ⟨before, by rw [World.with_apart same, known], says, founds.apart same⟩\n"),
)
change("enrolled", ("variable {world : World} {seen seen' objects objects' : List Object} {r : Roll}\n", """variable {world : World} {seen seen' objects objects' : List Object} {r : Roll}
/-- What another id's declaration has of its block it has in the world with one more. -/
theorem Founds.apart {id other : Int} {value : Value} {declared : Declared} {block : Option Block} (h : Founds world seen other value) (apart : other ≠ id) : Founds (world.with id declared block) seen other value :=
  let ⟨address, name, levels, type, kind, is, there, each⟩ := h
  ⟨address, name, levels, type, kind, is, there, fun facts same => let ⟨block, known, blocks⟩ := each facts same; ⟨block, by rw [World.with_block_apart apart]; exact known, blocks⟩⟩
"""))
change("admitting",
 ("{fields : List (String × Value)} {id : Int} {declared : Declared} (is : Fields world seen r fields) : Fields (world.with id declared) seen r fields", "{fields : List (String × Value)} {id : Int} {declared : Declared} {block : Option Block} (is : Fields world seen r fields) : Fields (world.with id declared block) seen r fields"),
 ("{items : List Value} {declared : Declared} {d : Value}", "{items : List Value} {declared : Declared} {block : Option Block} {d : Value}"),
 ("(founds : Founds world (r.seen state.objects) (items.length + 1) d)", "(founds : Founds (world.with (items.length + 1) declared block) (r.seen state.objects) (items.length + 1) d)"),
 ("Goes (world.with (items.length + 1) declared) r state after ∧", "Goes (world.with (items.length + 1) declared block) r state after ∧"),
 ("⟨fun before known => (by rw [none_] at known; cases known), so_far", "⟨⟨fun before known => (by rw [none_] at known; cases known), h.blockless none_⟩, so_far"),
 ("/-- A declaration that is no inductive type takes an id that is free or holds its promise; the environment goes on in the world that has it. -/", "/-- A declaration takes an id that is free or holds its promise; the environment goes on in the world that has it, and its block where it is a type's. -/"),
 ("(core : Bool) {declared : Declared} {d : Value} (state", "(core : Bool) {declared : Declared} {block : Option Block} {d : Value} (state"),
 ("(founds : ∀ id, Founds world (r.seen state.objects) id d)", "(founds : ∀ id, Founds (world.with id declared block) (r.seen state.objects) id d)"),
 ("Goes (world.with id declared) r state after)", "Goes (world.with id declared block) r state after)"),
 ("obtain ⟨items, listed, each, all⟩ := h.facts .log", "obtain ⟨items, listed, each, all, -⟩ := h.facts .log"),
 ("obtain ⟨items, listed, -, all⟩ := so_far.enrolled.facts .log", "obtain ⟨items, listed, -, all, -⟩ := so_far.enrolled.facts .log"),
 ("rfl, known, assumed⟩⟩\n", "rfl, known, assumed, blockless⟩⟩\n"),
 ("      have free : world.Free place declared := fun now known_ => by\n", "      have free : world.Free place declared := ⟨fun now known_ => by\n"),
 ("levels_same trivial, types trivial]\n", "levels_same trivial, types trivial], blockless⟩\n"),
)
OLD_ALL = "(all : ∀ other ∈ keys, ∃ declared, world.declared other = some declared ∧ declared.kind = .postulate)"
change("licensing",
 (OLD_ALL, "(blockless : world.block id = none) (all : ∀ other ∈ keys, world.Assumes other)"),
 ("  · exact ⟨declared, by rw [← at_, new]; exact known, assumed⟩\n", "  · rw [← at_, new]; exact ⟨declared, known, assumed, blockless⟩\n"),
 ("(promised_put known assumed all promised' entered)", "(promised_put known assumed free.2 all promised' entered)"),
 ("Ready world (.object r.record) shared objects :=\n  ⟨h.tells, equipped.rows.imp fun _ is => ⟨is.1, is.2.seen hide_sees⟩, equipped.constants.seen hide_sees⟩", "Ready world r.own (.object r.record) shared objects :=\n  ⟨fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among, h.tells, equipped.rows, equipped.constants⟩"),
)

change("declaring",
 ('''structure Ready (world : World) (environment : Value) (shared : List (String × Value)) (objects : List Object) : Prop where
  tells : Tells world objects environment
''', '''structure Ready (world : World) (own : Nat → Bool) (environment : Value) (shared : List (String × Value)) (objects : List Object) : Prop where
  old : ∀ address, own address = true → address < objects.length
  tells : Tells world (rolled own objects) (hide own objects) environment
'''),
 ("the environment tells of the world, and the constants kept once are kept. -/", "the environment, whose own places are these, tells of the world, and the constants kept once are kept. -/"),
 ("some rows ∧ TextRows objects rows\n  constants : Constants objects shared\n", "some rows ∧ TextRows (hide own objects) rows\n  constants : Constants (hide own objects) shared\n"),
 ('''theorem Ready.seen {environment : Value} {shared : List (String × Value)} {objects others : List Object} (h : Ready world environment shared objects) (sees : Sees objects others) : Ready world environment shared others :=
  ⟨h.tells.seen sees, h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩
''', '''theorem Ready.more {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) (more : List Object) : Ready world own environment shared (objects ++ more) :=
  have sees := hide_grows h.old more
  ⟨fun address is => by have := h.old address is; simp; omega, by rw [rolled_more h.old]; exact h.tells.seen sees, h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩
'''),
 ("def beginner (environment levels : Value) (shared : List (String × Value)) (at_ : Nat) : Site :=", "def beginner (outside : List (Nat × Object)) (environment levels : Value) (shared : List (String × Value)) (at_ : Nat) : Site :="),
 ("named := none, shared }", "named := none, shared, outside }"),
 ("theorem beginner_owns {environment levels : Value} {shared : List (String × Value)} {at_ : Nat} : (beginner environment levels shared at_).owned = [at_ + 16, at_, at_ + 11, at_ + 1, at_ + 2, at_ + 3, at_ + 6, at_ + 7, at_ + 8, at_ + 12, at_ + 13, at_ + 14] := rfl",
  "theorem beginner_owns {outside : List (Nat × Object)} {environment levels : Value} {shared : List (String × Value)} {at_ : Nat} : (beginner outside environment levels shared at_).owned = [at_ + 16, at_, at_ + 11, at_ + 1, at_ + 2, at_ + 3, at_ + 6, at_ + 7, at_ + 8, at_ + 12, at_ + 13, at_ + 14] ++ outside.map (·.1) := by\n  simp [Site.owned, Site.naming, beginner]"),
)
t = (K / "declaring.lean").read_text()
a = t.index("theorem beginner_sees"); b = t.index("  have fresh : ∀ k, (objects ++ beginning")
t = t[:a] + '''theorem beginner_sees {own : Nat → Bool} {environment levels : Value} {shared : List (String × Value)} {objects more : List Object} : Sees (hide own objects) ((beginner (rolled own objects) environment levels shared objects.length).seen (objects ++ more)) := by
  intro address object there shown
  obtain ⟨free, there⟩ := hidden_at there shown
  have low := (List.getElem?_eq_some_iff.mp there).1
  refine shown_at ((List.getElem?_append_left low).trans there) ?_
  rw [← Bool.not_eq_true, Site.own_is, beginner_owns, List.mem_append]
  rintro (is | is)
  · simp at is; omega
  · obtain ⟨one, among, rfl⟩ := List.mem_map.mp is
    rw [(rolled_is among).1] at free; cases free
theorem beginner_stands {own : Nat → Bool} {environment levels : Value} {shared : List (String × Value)} {objects : List Object} {names : List String} (ready : Ready world own environment shared objects) {site : Site}
    (site_is : site = beginner (rolled own objects) environment levels shared objects.length) (named : Items (site.seen (objects ++ beginning environment levels objects.length)) (names.map .text) levels) : Stands world [] site (objects ++ beginning environment levels objects.length) := by
  subst site_is
  have sees : Sees (hide own objects) ((beginner (rolled own objects) environment levels shared objects.length).seen (objects ++ beginning environment levels objects.length)) := beginner_sees
''' + t[b:]
t = t.replace("  have unowned : ∀ k ∈ [4, 5, 9, 10, 15], (beginner environment levels shared objects.length).own (objects.length + k) = false := by\n    intro k among; rw [← Bool.not_eq_true, Site.own_is, beginner_owns]; intro is; simp at is among; omega\n",
'''  have unowned : ∀ k ∈ [4, 5, 9, 10, 15], (beginner (rolled own objects) environment levels shared objects.length).own (objects.length + k) = false := by
    intro k among; rw [← Bool.not_eq_true, Site.own_is, beginner_owns, List.mem_append]
    rintro (is | is)
    · simp at is among; omega
    · obtain ⟨one, among, is⟩ := List.mem_map.mp is
      have := ready.old _ (rolled_is among).1; omega
''')
t = t.replace("((beginner environment levels shared objects.length).seen (objects ++ beginning environment levels objects.length))[objects.length + k]?", "((beginner (rolled own objects) environment levels shared objects.length).seen (objects ++ beginning environment levels objects.length))[objects.length + k]?")
t = t.replace("(ready.seen sees).tells, (ready.seen sees).rows, (ready.seen sees).constants, names, named.seen sees⟩\n  · rw [beginner_owns]; simp\n  · rw [beginner_owns]; intro address among; simp [beginning] at among ⊢; omega\n",
'''ready.tells.seen sees, ready.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, ready.constants.seen sees, names, named⟩
  · rw [beginner_owns, List.nodup_append]
    refine ⟨by simp, rolled_apart, fun one among other among' => ?_⟩
    obtain ⟨two, among', rfl⟩ := List.mem_map.mp among'
    have := ready.old _ (rolled_is among').1
    simp at among; omega
  · rw [beginner_owns]; intro address among
    rcases List.mem_append.mp among with among | among
    · simp [beginning] at among ⊢; omega
    · obtain ⟨one, among, rfl⟩ := List.mem_map.mp among
      have := ready.old _ (rolled_is among).1; simp; omega
''')
t = t.replace("  · trivial\n/-- What a check of a declaration begins with: a checker of its own, beside all that was. -/\n", "  · exact ⟨trivial, fun one among => have is := (rolled_is among).2; (List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1).trans is⟩\n/-- What a check of a declaration begins with: a checker of its own, beside all that was; the environment's own places stand outside it. -/\n")
a = t.index("theorem checker_comes"); b = t.index("/-! ### Closed terms -/")
t = t[:a] + '''theorem checker_comes {own : Nat → Bool} {environment levels : Value} {names : List String} {state : State} (ready : Ready world own environment state.globals state.objects) (named : Items (hide own state.objects) (names.map .text) levels) :
    Calls exported (key% "checker (Environment, list<text>) -> Checker") [environment, levels] state (Right fun value after => ∃ (s : Site) (more : List Object), value = .object s.checker ∧ s.environment = environment ∧ s.shared = state.globals ∧
      after = { state with objects := state.objects ++ more } ∧ Stands world [] s after.objects ∧ Sees (hide own state.objects) (s.seen after.objects) ∧ ∀ address, own address = true → address ∈ s.outside.map (·.1)) := by
  obtain ⟨address, rfl, there⟩ := named
  have there := hide_sees there (by nofun)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward text_list_copy _ (by exact there)
  rintro _ _ ⟨more, out, rfl, rfl, high, listed⟩
  refine (budget_is.calls _ _).mpr ?_
  straight []
  refine (memory_makes _ _ _).mpr ?_
  straight []
  refine (memory_makes _ _ _).mpr ?_
  straight []
  refine (checker_makes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_
  straight []
  generalize made : _ ++ [Object.record "Checker" _] = objects
  have made : objects = state.objects ++ more ++ beginning environment (.object out) (state.objects ++ more).length := by
    rw [← made]; simp only [beginning, List.length_append, List.append_assoc, List.cons_append, List.nil_append]
  have grown := ready.more more
  generalize site_is : beginner (rolled own (state.objects ++ more)) environment (.object out) state.globals (state.objects ++ more).length = s
  have sees : Sees (hide own (state.objects ++ more)) (s.seen objects) := by rw [← site_is, made]; exact beginner_sees
  have apart : own out = false := by cases is : own out with | false => rfl | true => have := ready.old out is; simp only at high; omega
  have stands : Stands world [] s objects := by
    subst made
    exact beginner_stands (shared := state.globals) (levels := .object out) grown site_is.symm ⟨out, rfl, sees (shown_at listed apart) (by nofun)⟩
  refine ⟨s, more ++ beginning environment (.object out) (state.objects ++ more).length, by rw [← site_is]; simp [beginner], by rw [← site_is]; rfl, by rw [← site_is]; rfl, by rw [made, List.append_assoc], stands, Sees.then (hide_grows ready.old more) sees, fun address is => ?_⟩
  rw [← site_is]
  exact List.mem_map_of_mem (f := (·.1)) (rolled_has is (List.getElem?_eq_getElem (grown.old address is)))

''' + t[b:]
(K / "declaring.lean").write_text(t)
print("changed")
