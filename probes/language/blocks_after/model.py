#!/usr/bin/env python3
"""The model changes for counts and ints, made in the clone's modules, each replacement counted."""
import pathlib
KNOT = pathlib.Path(__file__).parent / "knot"
SEVEN = "counting.yes, counting.no, counting.natural, counting.negative]"
FIVE = "counting.yes, counting.no]"
CHANGES = {
 "rules": [
  ("what its literals and the truths are; the int's two cases. -/", "what its literals and the truths are. -/", 1),
  ("  no : Term\n  natural : Term\n  negative : Term\n", "  no : Term\n", 1),
  ("  shortcut : Int → Option Shortcut\n  counting : Option Counting\n  /-- the types of a number and of a text, where they have one, and the truths a comparison of texts gives -/\n  number : Option Term\n",
   "  /-- what a function on counts is computed as, where it is; it may be named as more than one -/\n  shortcut : Int → Shortcut → Prop\n  counting : Option Counting\n  /-- the int's two cases -/\n  signs : Option (Term × Term)\n  /-- the type of a text, where it has one, and the truths a comparison of texts gives -/\n", 1),
  ("inductive Shortcut.Gives (counting : Counting) :", "inductive Shortcut.Gives (counting : Counting) (signs : Option (Term × Term)) :", 1),
  ("→ Gives counting .", "→ Gives counting signs .", 12),
  ("| whole : b ≤ a → ", "| whole : signs = some (natural, negative) → b ≤ a → ", 1),
  ("| below : a < b → ", "| below : signs = some (natural, negative) → a < b → ", 1),
  ("(.apply counting.natural result)", "(.apply natural result)", 1),
  ("(.apply counting.negative result)", "(.apply negative result)", 1),
  ("world.shortcut key = some shortcut →", "world.shortcut key shortcut →", 1),
  ("shortcut.Gives counting a b result", "shortcut.Gives counting world.signs a b result", 1),
  ("literal.count = some n → world.number = some type → Typed world hypotheses literal type", "literal.count = some n → world.counting = some counting → Typed world hypotheses literal counting.number", 1)],
 "growing": [
  ("world.shortcut id = some shortcut → larger.shortcut id = some shortcut", "world.shortcut id shortcut → larger.shortcut id shortcut", 1),
  ("  number : ∀ {type}, world.number = some type → larger.number = some type\n", "  signs : ∀ {signs}, world.signs = some signs → larger.signs = some signs\n", 1),
  ("mutual\ntheorem Equal.wider", "theorem Shortcut.Gives.wider {counting : Counting} {signs signs' : Option (Term × Term)} (within : ∀ {both}, signs = some both → signs' = some both) {shortcut : Shortcut} {a b : Nat} {result : Term} (h : shortcut.Gives counting signs a b result) : shortcut.Gives counting signs' a b result := by\n  cases h <;> (first | exact .whole (within (by assumption)) (by assumption) (by assumption) | exact .below (within (by assumption)) (by assumption) (by assumption) | (constructor <;> assumption))\nmutual\ntheorem Equal.wider", 1),
  ("(within.counting counts) a b gives", "(within.counting counts) a b (gives.wider within.signs)", 1),
  (".number is (within.number known)", ".number is (within.counting known)", 1),
  (SEVEN + ", term.Founded world\n", FIVE + ", term.Founded world\n  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.Founded world ∧ negative.Founded world\n", 1),
  ("∀ type, world.number = some type ∨ world.text = some type →", "∀ type, world.text = some type →", 1),
  ("  number := fun is => is\n", "  signs := fun is => is\n", 1),
  ("  · exact fun counting is term among => fits (whole.counting _ is _ among) (settled.counting _ is _ among)\n", "  · exact fun counting is term among => fits (whole.counting _ is _ among) (settled.counting _ is _ among)\n  · exact fun natural negative is => ⟨fits (whole.signs _ _ is).1 (settled.signs _ _ is).1, fits (whole.signs _ _ is).2 (settled.signs _ _ is).2⟩\n", 1),
  ("  · exact fun counting is term among => (settled.counting _ is _ among).wider within\n", "  · exact fun counting is term among => (settled.counting _ is _ among).wider within\n  · exact fun natural negative is => ⟨(settled.signs _ _ is).1.wider within, (settled.signs _ _ is).2.wider within⟩\n", 1)],
 "standing": [
  (SEVEN + ", Fit world [] 0 term\n", FIVE + ", Fit world [] 0 term\n  signs : ∀ natural negative, world.signs = some (natural, negative) → Fit world [] 0 natural ∧ Fit world [] 0 negative\n", 1),
  ("  /-- the types of a number and of a text -/\n  literals : ∀ type, world.number = some type ∨ world.text = some type →", "  /-- the type of a text -/\n  literals : ∀ type, world.text = some type →", 1),
  ("  literals := fun _ is => (whole.literals _ is).names_none\n", "  literals := fun _ is => (whole.literals _ is).names_none\n  counting := fun _ is => (whole.counting _ is _ (by simp)).names_none\n", 1)],
 "reaching": [
  ("  literals : ∀ type, world.number = some type ∨ world.text = some type → type.frees = []\n", "  literals : ∀ type, world.text = some type → type.frees = []\n  counting : ∀ counting, world.counting = some counting → counting.number.frees = []\n", 1),
  ("(bare.literals _ (.inl b))", "(bare.counting _ b)", 1),
  ("(bare.literals _ (.inr a))", "(bare.literals _ a)", 1)],
 "grown": [
  ("  number is := two.number (one.number is)\n", "  signs is := two.signs (one.signs is)\n", 1),
  ("  number : larger.number = world.number\n", "  signs : larger.signs = world.signs\n", 1),
  ("before.number", "before.signs", 1),
  ("    exact fits (whole.counting _ is _ among) (settled.counting _ is _ among)\n", "    exact fits (whole.counting _ is _ among) (settled.counting _ is _ among)\n  · intro natural negative is\n    rw [h.signs] at is\n    exact ⟨fits (whole.signs _ _ is).1 (settled.signs _ _ is).1, fits (whole.signs _ _ is).2 (settled.signs _ _ is).2⟩\n", 1),
  ("    exact (settled.counting _ is _ among).wider within\n", "    exact (settled.counting _ is _ among).wider within\n  · intro natural negative is\n    rw [h.signs] at is\n    exact ⟨(settled.signs _ _ is).1.wider within, (settled.signs _ _ is).2.wider within⟩\n", 1),
  ("rw [h.number, h.text] at is", "rw [h.text] at is", 2)],
 "tells": [
  ("world.shortcut id = some shortcut", "world.shortcut id shortcut", 1),
  ("∃ type natural negative sum minus above,\n", "∃ type natural negative sum minus above a b,\n", 1),
  ("∃ term, Held objects term value) ∧ ∀ counting, world.counting = some counting → Held objects counting.natural natural ∧ Held objects counting.negative negative", "∃ term, Held objects term value) ∧ world.signs = some (a, b) ∧ Held objects a natural ∧ Held objects b negative", 1),
  ("let ⟨type, natural, negative, sum, minus, above, there, each, held⟩ := h address is", "let ⟨type, natural, negative, sum, minus, above, a, b, there, each, known, one, two⟩ := h address is", 1),
  ("⟨type, natural, negative, sum, minus, above, sees there", "⟨type, natural, negative, sum, minus, above, a, b, sees there", 1),
  ("fun counting known => ⟨(held counting known).1.seen sees, (held counting known).2.seen sees⟩⟩", "known, one.seen sees, two.seen sees⟩", 1),
  ("∃ address number text truth yes no a b y n t,", "∃ address text truth yes no b y n t,", 1),
  ("[(\"number\", number), (\"text\", text), (\"truth\"", "[(\"text\", text), (\"truth\"", 1),
  ("    Held objects a number ∧ Held objects b text", "    Held objects b text", 1),
  (" ∧ (numbers = .nothing → world.number = some a) ∧ world.text", " ∧ world.text", 1),
  ("world.counting = some counting ∧ world.number = some counting.number ∧ Numbers", "world.counting = some counting ∧ Numbers", 1),
  ("(integers = .nothing ∨ ∃ address, integers = .object address) ∧ Splits", "(integers = .nothing ∧ world.signs = none ∨ ∃ address, integers = .object address) ∧ Splits", 1),
  ("fun ⟨counting, known, number, says⟩ => ⟨counting, known, number, says.seen sees back⟩", "fun ⟨counting, known, says⟩ => ⟨counting, known, says.seen sees back⟩", 1),
  ("rintro ⟨address, number, text, truth, yes, no, a, b, y, n, t, is, there, ha, hb, hy, hn, x, z, w, ht⟩", "rintro ⟨address, text, truth, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht⟩", 1),
  ("exact ⟨address, number, text, truth, yes, no, a, b, y, n, t, is, sees there (by nofun), ha.seen sees, hb.seen sees, hy.seen sees, hn.seen sees, x, z, w,", "exact ⟨address, text, truth, yes, no, b, y, n, t, is, sees there (by nofun), hb.seen sees, hy.seen sees, hn.seen sees, z, w,", 1)],
 "opening": [
  ("(gives : shortcut.Gives counting a b result)", "(gives : shortcut.Gives counting world.signs a b result)", 1),
  (SEVEN + ") :", FIVE + ") :", 1),
  ("| whole _ is => simp [Term.frees, bare (term := counting.natural) (by simp), Term.count_bare is]", "| whole signs _ is => simp [Term.frees, (whole.signs _ _ signs).1.names_none, Term.count_bare is]", 1),
  ("| below _ is => simp [Term.frees, bare (term := counting.negative) (by simp), Term.count_bare is]", "| below signs _ is => simp [Term.frees, (whole.signs _ _ signs).2.names_none, Term.count_bare is]", 1)],
 "shortcuts": [
  ("shortcut.Gives counting a b result", "shortcut.Gives counting world.signs a b result", 3),
  ("whole_numbers_forced integers_there _", "whole_numbers_forced (integers_there.imp And.left id) _", 3),
  ("obtain ⟨_, natural, negative, _, _, _, there, -, cases_⟩ := splits record rfl\n      obtain ⟨held3, held4⟩ := cases_ counting known\n", "obtain ⟨_, _, _, _, _, _, natural, negative, there, -, signs, held3, held4⟩ := splits record rfl\n", 3),
  ("low ((good _ (by simp)).anywhere _)", "low ((whole.signs _ _ signs).2.anywhere _)", 1),
  (".below low", ".below signs low", 1),
  (".whole (by omega)", ".whole signs (by omega)", 2),
  ("counts, (good _ (by simp)).anywhere _, fit _ _⟩⟩", "counts, (whole.signs _ _ signs).1.anywhere _, fit _ _⟩⟩", 1),
  ("omega), (good _ (by simp)).anywhere _, by simp [Fit]⟩⟩", "omega), (whole.signs _ _ signs).1.anywhere _, by simp [Fit]⟩⟩", 1),
  ("rcases speaks with ⟨is, -⟩ | ⟨counting', known', -, _,", "rcases speaks with ⟨is, -⟩ | ⟨counting', known', _,", 1),
  ("speaks.imp And.left fun ⟨_, _, _, address,", "speaks.imp And.left fun ⟨_, _, address,", 1)],
 "firing": [("world.shortcut id = some shortcut", "world.shortcut id shortcut", 2)],
 "checker_doors": [],
}
CHANGES["quotients_noted"] = CHANGES["noted_light"] = [
  ("fits (whole.counting _ is _ among),", "fits (whole.counting _ is _ among), signs := fun _ _ is => ⟨fits (whole.signs _ _ is).1, fits (whole.signs _ _ is).2⟩,", 1),
  ("counting := settled.counting,", "counting := settled.counting, signs := settled.signs,", 1)]
CHANGES["fresh_environment"] = CHANGES["trial_env"] = [("⟨fun _ => none, fun _ => none, fun _ => none, none,", "⟨fun _ => none, fun _ => none, fun _ _ => False, none,", 1)]
CHANGES["grounds"] = [("∀ value ∈ [a, b, c, d, e], ∃ term", "∀ value ∈ [b, c, d, e], ∃ term", 1), ("{a b c d e : Value} : objects[address]? = some (.record \"Literals\" [(\"number\", a), ", "{b c d e : Value} : objects[address]? = some (.record \"Literals\" [", 1)]
CHANGES["grounds_read"] = [
  ("rcases literal with rfl | ⟨address, number, text, truth, yes, no, a, b, y, n, t, rfl, there, ha, hb, hy, hn, -, -, -, ht⟩", "rcases literal with rfl | ⟨address, text, truth, yes, no, b, y, n, t, rfl, there, hb, hy, hn, -, -, ht⟩", 1),
  ("rintro value (rfl | rfl | rfl | rfl | rfl) <;> first | exact ⟨_, ha⟩ | exact", "rintro value (rfl | rfl | rfl | rfl) <;> first | exact", 1),
  ("⟨rfl, -⟩ | ⟨counting, -, -, says⟩", "⟨rfl, -⟩ | ⟨counting, -, says⟩", 1),
  ("rcases some_ with rfl | ⟨address, rfl⟩", "rcases some_ with ⟨rfl, -⟩ | ⟨address, rfl⟩", 1),
  ("obtain ⟨type, natural, negative, sum, minus, above, there, each, -⟩ := splits _ rfl", "obtain ⟨type, natural, negative, sum, minus, above, _, _, there, each, -⟩ := splits _ rfl", 1)]
def main():
    for name, changes in CHANGES.items():
        path = KNOT / f"{name}.lean"; text = path.read_text()
        for old, new, count in changes:
            assert text.count(old) == count, (name, old[:80], text.count(old), count)
            text = text.replace(old, new)
        path.write_text(text)
main()
