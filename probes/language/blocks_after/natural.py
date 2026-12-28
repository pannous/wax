"""Typing gets naturals and a record's exact field names."""
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
def swap(name, pairs):
    p = KNOT / name; t = p.read_text()
    for a, b in pairs:
        assert t.count(a) == 1, (name, t.count(a), a[:80]); t = t.replace(a, b)
    p.write_text(t)
swap("typing.lean", [
 ("  | int | truth | text | any | never\n", "  | int | natural | truth | text | any | never\n"),
 ("  | int (n : Int) : Is L atom objects .int (.int n)\n", "  | int (n : Int) : Is L atom objects .int (.int n)\n  | natural (n : Nat) : Is L atom objects .natural (.int n)\n"),
 ("(read : String → Value) : objects[address]? = some (.record word held) →\n", "(read : String → Value) : objects[address]? = some (.record word held) → held.map (·.1) = fields.map (·.1) →\n"),
 ("  | int | truth | text | any | missing => constructor\n", "  | int | natural | truth | text | any | missing => constructor\n"),
 ("  | record read there reads _ ih => exact .record read (sees there (by nofun)) reads ih", "  | record read there names reads _ ih => exact .record read (sees there (by nofun)) names reads ih"),
 ("  | number {n : Int} : Types L program variables gives (.number n) (.plain .int)\n", "  | number {n : Int} : Types L program variables gives (.number n) (.plain .int)\n  | natural {n : Nat} : Types L program variables gives (.number n) (.plain .natural)\n"),
])
swap("typed_comes.lean", [
 ("theorem Is.made {atom", """theorem zip_names {α β : Type} {as : List α} {bs : List β} : ∀ {names : List String}, as.length = bs.length → (names.zip as).map (·.1) = (names.zip bs).map (·.1) := by
  induction as generalizing bs with
  | nil => intro names same; cases bs with | nil => simp | cons => cases same
  | cons a as ih => intro names same; cases bs with
    | nil => cases same
    | cons b bs => cases names with
      | nil => rfl
      | cons name names => simp only [List.zip_cons_cons, List.map_cons]; rw [ih (Nat.succ.inj same)]
theorem Is.made {atom"""),
 (".getD .nothing) there (fun field of among => ?_) fun field of among => ?_", ".getD .nothing) there (zip_names each.length.symm) (fun field of among => ?_) fun field of among => ?_"),
])
swap("typed_sound.lean", [
 ("  | number => exact inside.here (.int _)\n", "  | number => exact inside.here (.int _)\n  | natural => exact inside.here (.natural _)\n"),
 ("@record _ _ address held read there reads all", "@record _ _ address held read there _ reads all"),
])
swap("grounds_read.lean", [("(\"not_above\", above)]).getD .nothing) there ?_ ?_)", "(\"not_above\", above)]).getD .nothing) there rfl ?_ ?_)")])
swap("infer.lean", [
 ('| .int => "int" | .truth', '| .int => "int" | .natural => "natural" | .truth'),
 ('("parameters", .int)', '("parameters", .natural)'),
])
