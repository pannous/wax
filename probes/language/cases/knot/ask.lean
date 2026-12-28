import texting
open Language.Kernel Language.Forms
#eval [key% "has (map<text, text>, text) -> bool", key% "key_place (map<text, text>, text) -> int", key% "# (map<text, text>, text) -> text", key% "texts_folded (Checker, text, Term, Term) -> Term?", key% "index_of (list<text>, text) -> int",key% "iota (Checker, RecursorFacts, (Term) -> Term, list<Term>) -> Term?", key% "case_computed (Checker, Term) -> Term", key% "case_place (RecursorFacts, Term) -> int", key% "as_case (Checker, Term) -> Term", key% "case_standing (Checker, RecursorFacts, Term) -> Term?"].map (endless.contains ·)
