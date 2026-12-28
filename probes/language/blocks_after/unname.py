import re
def edit(p, pairs, cut=()):
    s=open(p).read()
    for a,b in cut:
        i=s.index(a); j=s.index(b,i); s=s[:i]+s[j:]
    for a,b,*n in pairs:
        n=n[0] if n else 1
        assert s.count(a)==n,(p,a[:90],s.count(a)); s=s.replace(a,b)
    open(p,'w').write(s)
edit('mapped.lean',[("a function that changes nothing, the names of a block's types, and lists","a function that changes nothing, and lists")],[("/-- The names of a block's types, as they are written. -/","/-! ### Lists of a check's own -/")])
N=" (named : NamesTypes ((s.by held).seen state.objects) names w)"
edit('cased.lean',[
 ("(of : String) (entered","(of : Nat) (entered"),
 ('(cased% "of") = some (.text of) ∧','(cased% "of") = some (.int (of + 1)) ∧'),
 ('{names : List String} {of : String} {case : Term} {c w : Value}','{block : WrittenBlock} {of : Nat} {case : Term} {c w : Value}'),
 (N+" (among_ : of ∈ names)"," (written : Writes ((s.by held).seen state.objects) block w)"),
 ('"case_checked (BlockCheck, WrittenCase, text) -> CaseFacts"','"case_checked (BlockCheck, WrittenCase, int) -> CaseFacts"',4),
 ('[.object b, c, .text of]','[.object b, c, .int (of + 1)]'),
 ('(typedBy types\') (names.idxOf of) case found','(typedBy types\') of case found'),
 ('(cased% "of") = some (.text of) := fun','(cased% "of") = some (.int (of + 1)) := fun'),
 ('''    have named := named.seen sees0
''',''),
 ('''    turning [b_reads, b_part, read_made, write_made, block_is]
    onward type_names_is (State.mk _ _ _ _) (by exact named.seen (Sees.more m7))
    rintro _ _ ⟨m8, q, rfl, rfl, -, names_there⟩
    turning [of_reads, read_made, write_made]
    refine (text_placed of ⟨q, rfl, by exact names_there⟩ _).mpr ?_
''','''    turning [of_reads, read_made, write_made]
'''),
 (', among_]\n      exact ⟨fun _',']\n      exact ⟨fun _'),
 (', among_]\n    refine ⟨fun _',']\n    refine ⟨fun _'),
 ('obtain rfl : place = names.idxOf of := by omega','obtain rfl : place = of := by omega'),
 ('(by exact Sees.then (Sees.more m7) (Sees.more m8))','(by exact Sees.more m7)'),
 ('m7 ++ (m8 ++ m9) = m','m7 ++ m9 = m'),
])
edit('given_types.lean',[
 (" ∧ ∀ name, NamesType ((s.by held).seen state.objects) name v → NamesType objects name value) [("," ) [(".replace(" )",")")),
 ("""rfl, record_, hx.seen (since1.then since2).sees, ?_⟩, ?_⟩
  · exact (told.each g out_there (by omega) (fun case value is => is.seen since2.sees)).seen since2.sees fun _ _ is => is
  · rintro name' ⟨address', x', cases', is, there'⟩
    cases is
    cases there.symm.trans there'
    exact ⟨objects1.length, x, .object out, rfl, record_⟩
""","""rfl, record_, hx.seen (since1.then since2).sees, ?_⟩⟩
  exact (told.each g out_there (by omega) (fun case value is => is.seen since2.sees)).seen since2.sees fun _ _ is => is
"""),
 ("/-- The block: the names of its types stay. -/","/-- The block: each of its types. -/"),
 ("{w : Value} {names : List String}","{w : Value}"),
 ("\n    (named : NamesTypes ((s.by held).seen state.objects) names w) (asks","\n    (asks"),
 (" ∧ NamesTypes objects names value","",2),
 ("""  obtain ⟨_, _, _, _, is, there', _, items', rfl, listed', long', each'⟩ := named
  cases is; cases there.symm.trans there'; cases listed.symm.trans listed'
""",""),
 ("(Itemwise (block.types.zip names) fun one objects value => WritesType objects (one.1.turned g) value ∧ NamesType objects one.2 value)\n    (.lasts fun sees is => ⟨is.1.seen sees, let ⟨a, x, cases, is, there⟩ := is.2; ⟨a, x, cases, is, sees there (by nofun)⟩⟩)","(Itemwise block.types fun type objects value => WritesType objects (type.turned g) value)\n    (.lasts fun sees is => is.seen sees)"),
 ("    have name_is := List.getElem?_eq_getElem (l := names) (i := results.length) (by omega)\n",""),
 ("    generalize names[results.length]'(by omega) = name at name_is\n",""),
 ("    obtain ⟨other', at_other', named⟩ := each' results.length _ name_is\n    cases at_.symm.trans at_other; cases at_.symm.trans at_other'\n","    cases at_.symm.trans at_other\n"),
 ("told.next (fun sees is => ⟨is.1.seen sees, let ⟨a, x, cases, is, there⟩ := is.2; ⟨a, x, cases, is, sees there (by nofun)⟩⟩) sees2 (one := (type, name)) (by simp [List.getElem?_zip_eq_some, type_is, name_is]) ⟨is.1, is.2 _ (let ⟨a, x, cases, is, there⟩ := named; ⟨a, x, cases, is, sees there (by nofun)⟩)⟩","told.next (fun sees is => is.seen sees) sees2 type_is is"),
 ("  have total : results.length = (block.types.zip names).length := by rw [List.length_zip]; omega\n",""),
 ("rfl, record_, ?_⟩, ⟨objects1.length, levels, _, .object out, rfl, record_, ?_⟩⟩\n","rfl, record_, ?_⟩⟩\n"),
 (N.replace(" (named","\n    (named")+" (hv","\n    (hv"),
 ("{names : List String}",""),
 (" h writes named (by"," h writes (by"),
])
s=open('given_types.lean').read()
i=s.index("  · have := (told.each (fun one => one.1.turned g)"); j=s.index("rests_on cases_mapped_goes")
s=s[:i]+"  exact (told.each (·.turned g) out_there (by omega) (fun type value is => is.seen since2.sees)).seen since2.sees fun _ _ is => is\n"+s[j:]
open('given_types.lean','w').write(s)
edit('finding.lean',[
 ('(key% "λ (fn λ<BlockCheck, BlockType>, WrittenCase) -> CaseFacts")','(key% "λ (fn λ<BlockCheck, int>, WrittenCase) -> CaseFacts")'),
 ('(key% "λ (fn λ<BlockCheck>, BlockType) -> list<CaseFacts>")','(key% "λ (fn λ<Unnested, BlockCheck>, int) -> list<CaseFacts>")'),
])
