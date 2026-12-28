#!/usr/bin/env python3
"""What moves to another roll moves by what the rolls show."""
import pathlib
exec(open("../beside2.py").read().split('edit("enrolled.lean"')[0])
p = pathlib.Path("tells.lean"); t = p.read_text()
t = t.replace("(all : ∀ one ∈ roll, one ∈ others')", "(back : ∀ after, Shows others' others after → Shows roll objects after)")
t = t.replace("(all : ∀ one ∈ roll, one ∈ others) : Stood", "(back : ∀ after, Shows others seen' after → Shows roll seen after) : Stood")
t = t.replace("  fun _ shows => h _ ((shows.fewer all).before sees)\n", "  fun _ shows => h _ (back _ shows)\n")
t = t.replace("(h : Stood roll seen address object) (sees : Sees seen seen') (back", "(h : Stood roll seen address object) (back")
t = t.replace("there.seen sees all", "there.seen back").replace("g.seen sees all", "g.seen sees back").replace("says.seen sees all", "says.seen sees back")
t = t.replace("speaks.seen sees fun _ among => among,", "speaks.seen sees fun _ shows => shows.before sees,")
assert " all⟩" not in t[t.index("def Stood"):t.index("/-- A type's declaration has")]
p.write_text(t)
edit("enrolled.lean", [("h.speaks.seen sees fun _ among => among", "h.speaks.seen sees fun _ shows => shows.before sees"),
 ("is.speaks.seen (fun there _ => there) fun one among => rolled_has (Roll.own_is.mpr ⟨.beside, List.mem_map_of_mem among⟩) (h.facts .beside one among).1,", "is.speaks.seen (fun there _ => there) fun _ shows => shows.fewer fun one among => rolled_has (Roll.own_is.mpr ⟨.beside, List.mem_map_of_mem among⟩) (h.facts .beside one among).1,")])
edit("opening.lean", [("h.seen since.sees fun _ among => among", "h.seen since.sees fun _ shows => shows.before since.sees")])
edit("declaring.lean", [("speaks.seen hide_sees,", "speaks.seen hide_sees back,")])
edit("recursors_told.lean", [("speaks.seen sees,", "speaks.seen sees back,")])
edit("concluding.lean", [("⟨record, number, text, truth, yes, no, a, b, y, n, rfl, there, -, held, -, -, -, known, -⟩", "⟨record, number, text, truth, yes, no, a, b, y, n, _, rfl, there, -, held, -, -, -, known, -⟩")])
edit("texting.lean", [("⟨record, number, text, truth, yes, no, a, b, y, n, rfl, there, -, -, hy, hn, -, -, known⟩", "⟨record, number, text, truth, yes, no, a, b, y, n, _, rfl, there, -, -, hy, hn, -, -, known, -⟩")])
edit("spelling.lean", [("⟨record, number, _, _, _, _, _, _, _, counting, rfl, there, -, known, held, -⟩", "⟨counting, -, known, record, _, _, _, _, rfl, there, ⟨number, number_at, held⟩, -⟩"),
 ("⟨record, number, _, _, _, _, _, _, _, _, rfl, there, held, -, -, -, known, -⟩", "⟨record, number, _, _, _, _, _, _, _, _, _, rfl, there, held, -, -, -, known, -⟩"),
 ("↓(kept_ _).calls, part_is (hide_sees there (by nofun))]", "↓(kept_ _).calls, part_is (there _ since4.stands.shows), number_at]")])
edit("shortcuts.lean", [("fun ⟨address, _, _, _, _, _, _, _, _, _, is, _⟩ => ⟨address, is⟩", "fun ⟨_, _, _, address, _, _, _, _, is, _⟩ => ⟨address, is⟩"),
 ("⟨_, number, zero_, successor, truth, yes, no, equality, shortcuts, counting', same, there, known', -, -, -, -, held_yes, held_no, -⟩", "⟨counting', known', -, _, _, _, _, _, same, there, -, -, -, ⟨yes, yes_at, held_yes⟩, ⟨no, no_at, held_no⟩, -⟩"),
 ("cases holds <;> straight [part_is (hide_sees there (by nofun)), List.lookup]", "cases holds <;> straight [part_is (there _ since.stands.shows), yes_at, no_at]"),
])
t = pathlib.Path("shortcuts.lean").read_text(); assert t.count("there, cases_⟩ := splits record rfl") == 3
pathlib.Path("shortcuts.lean").write_text(t.replace("there, cases_⟩ := splits record rfl", "there, -, cases_⟩ := splits record rfl"))
