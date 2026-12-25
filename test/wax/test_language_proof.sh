#!/usr/bin/env bash
# The theorems about wax's own source (notes/language-proof.md): `wax verify --lean` exports the functions a program of
# wax/proofs/language names, and Lean checks the theorems beside it about those exported definitions.
source "$(dirname "$0")/compile.sh"
language="$tree/wax/proofs/language"
command -v lean >/dev/null || { skipped "the theorems about wax's own source" "no lean on PATH"; exit "$failures"; }
wax=$(tools_built) || exit 1
folder="$data/language_proof.$$"
mkdir -p "$folder"

# what Lean says of the theorems of this name about this program's export: each theorem and the axioms it rests on, or its errors
theorems_said() {
	local export="$folder/$1.export.lean" checked="$folder/$1.lean"
	"$wax" verify --lean "$export" "$language/$1.wax" >"$folder/$1.said" 2>&1 || { cat "$folder/$1.said"; return; }
	{ echo 'import Lean'; cat "$export" "$language/names.lean" "$language/$1.lean"; } >"$checked"
	lean "$checked" 2>&1
}

check "the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels" "$(theorems_said levels)" \
"isZero_sound rests on propext
neverZero_sound rests on Quot.sound, propext
simplified_value rests on Quot.sound, propext
imaxLevel_value rests on Quot.sound, propext
lastStep_sound rests on + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelAtMost_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelsEqual_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool"
# Source: wiki/certificate.md (`--again`), wiki/proof.md "A second opinion"
check "a Lean file proves the types library's laws itself, none taken from its certificates" "$(/usr/bin/grep -ac '·certified' "$folder/levels.export.lean")" "0"
exit "$failures"
