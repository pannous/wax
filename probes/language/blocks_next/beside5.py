#!/usr/bin/env python3
"""Two parts beside: what is said of counts, and all else that changes."""
import pathlib
exec(open("../beside2.py").read().split('edit("enrolled.lean"')[0])
edit("enrolled.lean", [
 ("| heldAs | beside\nderiving", "| heldAs | counts | beside\nderiving"),
 (".heldAs, .beside]\n", ".heldAs, .counts, .beside]\n"),
 ("  /-- what else changes: places of the environment's records and of lists being filled, each with what is there -/\n  beside :", "  /-- the record of the counts and its list, each with what is there -/\n  counts : List (Nat × Object) := []\n  /-- what else changes: lists being filled, each with what is there -/\n  beside :"),
 ("  | .beside => r.beside.map (·.1)\n", "  | .counts => r.counts.map (·.1)\n  | .beside => r.beside.map (·.1)\n"),
 ("speaks : Speaks world r.beside seen fields", "speaks : Speaks world r.counts seen fields"),
 ("  | .beside => ∀ one ∈ r.beside, objects[one.1]? = some one.2 ∧ one.2 ≠ .hidden\n", "  | .counts => Listing r.counts objects\n  | .beside => Listing r.beside objects\n"),
 ("/-- What stands in a part. An id", "/-- Places apart from each other, each with what is there. -/\ndef Listing (all : List (Nat × Object)) (objects : List Object) : Prop := (all.map (·.1)).Nodup ∧ ∀ one ∈ all, objects[one.1]? = some one.2 ∧ one.2 ≠ .hidden\n/-- What stands in a part. An id"),
 ("  | beside => exact fun one among => ⟨(same _ (List.mem_map_of_mem among)).trans (h one among).1, (h one among).2⟩\n", "  | counts | beside => exact ⟨h.1, fun one among => ⟨(same _ (List.mem_map_of_mem among)).trans (h.2 one among).1, (h.2 one among).2⟩⟩\n"),
 ("⟨.beside, List.mem_map_of_mem among⟩) (h.facts .beside one among).1", "⟨.counts, List.mem_map_of_mem among⟩) ((h.facts .counts).2 one among).1"),
 ("| heldAs | beside => exact h\n", "| heldAs | counts | beside => exact h\n"),
])
edit("licensing.lean", [("  case beside =>\n    obtain ⟨one, member, rfl⟩ := List.mem_map.mp among\n    exact ⟨_, h one member⟩\n", "  case counts | beside =>\n    obtain ⟨one, member, rfl⟩ := List.mem_map.mp among\n    exact ⟨_, h.2 one member⟩\n")])
edit("quotients_noted.lean", [("(world.making maker) r.beside (r.seen", "(world.making maker) r.counts (r.seen")])
edit("fresh_environment.lean", [("  | beside => exact fun _ none_ => absurd none_ (by simp [Roll.new])\n", "  | counts | beside => exact ⟨by simp [Roll.new], fun _ none_ => absurd none_ (by simp [Roll.new])⟩\n")])
