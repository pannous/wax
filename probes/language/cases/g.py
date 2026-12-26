#!/usr/bin/env python3
"""What Lean says of a draft module, each message once and only its goals: g.py <module> [longest message] [--facts]"""
import re, subprocess, sys

def main():
    facts = "--facts" in sys.argv
    words = [w for w in sys.argv[1:] if not w.startswith("--")]
    longest = int(words[1]) if len(words) > 1 else 1200
    said = subprocess.run(["bash", "l.sh", words[0], "400000"], capture_output=True, text=True).stdout
    seen = set()
    for message in re.split(r"\n(?=[\w]+\.lean:\d+:\d+: |case |[\w.]+ rests on|\w+\.olean )", said):
        if "linter" in message or "is not explicitly referenced" in message or "simp argument is unused" in message:
            continue
        head, goal, rest = message.partition("⊢")
        text = message if facts or not goal else head.split("\n")[0] + "\n⊢" + rest
        body = re.sub(r"\.lean:\d+:\d+", "", text)
        text = re.sub(r"\d+#\d+ (?=\w+ \(| ?[^\s\"]+ \()", "", text)
        if body not in seen:
            seen.add(body)
            print(text[:longest])
main()
