#!/usr/bin/env bash
# wax verify --answers (wiki/proof.md "A second opinion", wax/prove/answers.wax): a question the provers leave open,
# proved elsewhere, counts as proved on a record signed by the key wax holds, for that question alone.
# Run it with bash test/wax/test_answers.sh; its modules run on the native wax on PATH. The records here are signed
# by a key made for the run, which the copy of the wax folder names as the signer's
source "$(dirname "$0")/compile.sh"
wax=$(tools_built) || exit 1
folder="$data/answers.$$"
mkdir -p "$folder/moved"
cloned "$(dirname "$wax")" "$folder/bin"
ssh-keygen -q -t ed25519 -N '' -C '' -f "$folder/key" </dev/null
signers="$folder/bin/wax-seed/certificates/allowed_signers"
own_signers=$(grep '^wax ' "$signers")
rm -f "$signers"
printf '%s\nwean namespaces="wean-certificate" %s\n' "$own_signers" "$(cat "$folder/key.pub")" >"$signers"

# no square is twice another: true, and past what wax's provers find
cat >"$folder/root.wax" <<'EOF'
squared(n: nat): nat := (n + 1) * (n + 1)
law root(a: nat, b: nat): squared(a) != 2 * squared(b)
EOF
# the same law of the same word, which means another thing here and is false
cat >"$folder/other.wax" <<'EOF'
squared(n: nat): nat := (n + 1) * (n + 1) * 0
law root(a: nat, b: nat): squared(a) != 2 * squared(b)
EOF
# the same law and the same numbers, the result's condition another, which a proof inside the statement proves
cat >"$folder/positive.wax" <<'EOF'
squared(n: nat): int where it > 0 := (n + 1) * (n + 1)
law root(a: nat, b: nat): squared(a) != 2 * squared(b)
EOF
# a law of a function whose result is a nat by an axiom
cat >"$folder/assuming.wax" <<'EOF'
axiom bounded(a: int): a * a * a * a + a * a * a - a >= -100
stepped(a: int): nat := {
	bounded(a)
	a * a * a * a + a * a * a - a + 100
}
law root(a: int, b: nat): (stepped(a) + 1) * (stepped(a) + 1) != 2 * ((b + 1) * (b + 1))
EOF
# the first program again, at other lines of another file
cat >"$folder/moved/again.wax" <<'EOF'
# a comment, and a word before it
other(n: nat): nat := n + 7

squared(n: nat): nat := (n + 1) * (n + 1)
law root(a: nat, b: nat): squared(a) != 2 * squared(b)
law rooted(a: nat): squared(a) != 2 * squared(a) := by root
EOF
# what verify says of a program: its verdicts and what stands beside them, the closing list left out
said() { "$folder/bin/wax" verify "$@" 2>&1 | grep -vE '^rests on|^certificates:'; }
verdicts() { said "$@" | grep -E '^root(ed)?: '; }
question() { said --lean "$1.lean" --questions "$1.wax" >/dev/null; sed -n 's/^theorem «question \([0-9a-f]*\)».*/\1/p' "$1.lean" | head -1; }
# a signed file of one record: its name, its question, then any field to write otherwise
CHECKERS='[{"name":"wean","lean":"4.34.1","files":[]},{"name":"lean","lean":"4.34.1","files":[]}]'
AXIOMS='[{"name":"propext"},{"name":"Classical.choice"}]'
record() {
	local file="$folder/$1.jsonl" format=${3:-2} uses=${4:-[]} axioms=${5:-$AXIOMS}
	printf '{"axioms":%s,"checkers":%s,"format":%s,"question":"%s","uses":%s}\n' "$axioms" "$CHECKERS" "$format" "$2" "$uses" >"$file"
	ssh-keygen -q -Y sign -f "$folder/key" -n wean-certificate "$file" 2>/dev/null
	echo "$file"
}
asked=$(question "$folder/root")
check "a law the provers leave open is one question" "${#asked}" "64"
check "a question asked again, its proofs kept by the run before, is the same question" "$(question "$folder/root")" "$asked"
check "the law of the same word defined otherwise is another question" "$([ "$(question "$folder/other")" != "$asked" ] && echo another)" "another"
check "a law whose function's result has another condition is another question" "$(question "$folder/positive" | grep -vc "$asked")" "1"
answers=$(record answers "$asked")
check "a law a signed record answers is Proved, its checkers and classical choice named" "$(verdicts --answers "$answers" "$folder/root.wax")" "root: Proved, rests on wean, lean, Classical.choice"
check "the same definitions in another file have the same question, and a law by it rests on the same" "$(verdicts --answers "$answers" "$folder/moved/again.wax")" "root: Proved, rests on wean, lean, Classical.choice
rooted: Proved, rests on wean, lean, Classical.choice"
check "a law a record answers rests on the axiom a proof inside its statement uses" "$(verdicts --answers "$(record assumed "$(question "$folder/assuming")")" "$folder/assuming.wax" | grep -o bounded | sort -u)" "bounded"
check "without the records the law is not proved, whatever a run with them left beside it" "$(said "$folder/root.wax" | grep -c Proved)" "0"
other=$(said --answers "$answers" "$folder/other.wax")
check "a false law is not proved by the record of a true one of its name" "$(grep -c Proved <<<"$other") $(grep -c 'are of no question' <<<"$other")" "0 1"
# a record wax does not take leaves the law open and says why
refused() { said --answers "$1" "$folder/root.wax" | grep 'is refused' | sed "s|.*$folder/||"; }
changed="$folder/changed.jsonl"
sed 's/4\.34\.1/4.34.2/' "$answers" >"$changed" && cp "$answers.sig" "$changed.sig"
check "a record changed by one byte is refused" "$(said --answers "$changed" "$folder/root.wax" | grep -c Proved) $(said --answers "$changed" "$folder/root.wax" | grep -c 'changed.jsonl is not signed by the key')" "0 1"
check "a record of another format is refused" "$(refused "$(record older "$asked" 1)")" "older.jsonl line 1 is refused: its format is 1, this wax reads 2"
check "a record built on others is refused" "$(refused "$(record built "$asked" 2 '["00"]')")" "built.jsonl line 1 is refused: its proof is built on other records"
check "a record resting on another axiom is refused by the axiom's name" "$(refused "$(record trusting "$asked" 2 '[]' '[{"name":"Lean.ofReduceBool"}]')")" "trusting.jsonl line 1 is refused: its proof rests on the axiom Lean.ofReduceBool"
printf 'use constructive\n' | cat - "$folder/root.wax" >"$folder/constructive.wax"
check "use constructive refuses an answer resting on classical choice" "$(said --answers "$answers" "$folder/constructive.wax" | grep -c 'refused by constructive logic: it rests on Classical.choice')" "1"
# the sample's record, signed by wean, read with the keys wax comes with
cp "$tree"/samples/proofs/root_two.{wax,jsonl,jsonl.sig} "$folder/moved/"
check "the sample root_two is Proved by Lean's proof, signed by wean" "$("$wax" verify --answers "$folder/moved/root_two.jsonl" "$folder/moved/root_two.wax" 2>&1 | grep '^root_two: ')" "root_two: Proved, rests on wean, lean, Classical.choice"
rm -rf "$folder"
exit $((failures > 0))
