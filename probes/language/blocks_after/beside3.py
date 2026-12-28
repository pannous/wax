#!/usr/bin/env python3
"""The shortcuts' functions read what is said of counts from the environment's own places."""
import pathlib
exec(open("../beside2.py").read().split('edit("enrolled.lean"')[0])
edit("firing.lean", [
 ("→ Numbers world counting (s.seen state.objects) numbers →", "→ Numbers world counting s.outside (s.seen state.objects) numbers →"),
 ("  have says := says.seen since.sees\n", "  have says := says.outside since\n"),
 ("    obtain ⟨address, _, zero_, successor, _, _, _, _, _, rfl, record, -, held_zero, held_next, -⟩ := _root_.id says\n    have part := part_is (hide_sees record (by nofun))\n", "    obtain ⟨address, _, _, _, _, rfl, record, -, ⟨zero_, zero_at, held_zero⟩, ⟨successor, next_at, held_next⟩, -⟩ := _root_.id says\n    have part := part_is (record _ since.stands.shows)\n"),
 ("straight [reads_head, part, List.lookup]", "straight [reads_head, part, zero_at]"),
 ("      straight [part, List.lookup]\n", "      straight [part, next_at]\n"),
 ("{seen : List Object} (state : State) (sees : Sees seen state.objects) (reads : ∀ locals, (State.mk locals state.globals state.objects state.world).part \"shortcuts\"", "{roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (reads : ∀ locals, (State.mk locals state.globals state.objects state.world).part \"shortcuts\""),
 ("(says : Bounds world seen list)", "(says : Bounds world roll seen list)"),
 ("  have here := sees there (by nofun)\n", "  have sees := shows.sees\n  have here := there _ shows\n"),
 ("rfl, record, named, some_id, kept_⟩ := each", "rfl, record, named, some_id, kept_, -⟩ := each"),
 ("⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, counting, rfl, there, known, -, hn, hz, hs, hy, ho, bounds⟩\n", "⟨counting, known, -, says⟩\n"),
 ("  have says : Numbers world counting (s.seen state.objects) (.object record) := ⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, rfl, there, hn, hz, hs, hy, ho, bounds⟩\n", "  obtain ⟨record, _, shortcuts, _, _, rfl, there, -, -, -, -, -, shortcuts_at, bounds, -⟩ := _root_.id says\n"),
 ("(by exact hide_sees) (list := shortcuts) (fun locals => by straight [part_is (hide_sees there (by nofun)), List.lookup])", "(by exact h.shows) (list := shortcuts) (fun locals => by straight [part_is (there _ h.shows), shortcuts_at])"),
 ("(by exact says.seen since1.sees)", "(by exact says.outside since1)"),
 ("(by exact says.seen (since1.then since2).sees)", "(by exact says.outside (since1.then since2))"),
])
