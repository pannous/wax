exec(open('../refit7.py').read().split("edit('rows.lean'")[0])
edit('sound.lean',[
("    have h := straight_ends (code := [.LOCAL_SET limit_place, .CONST","    rw [count_code, List.append_assoc, List.append_assoc] at h\n    have h := straight_ends (code := [.LOCAL_SET limit_place, .CONST"),
(" (by simpa only [count_code, List.append_assoc] using h)\n"," h\n"),
("(by simp only [List.singleton_append, straight, good1.size_is, size_set, limit_takes.2.1, place_takes.2.1, ite_true])","(by simp [straight, good1.size_is, limit_takes.2.1, place_takes.2.1]; rfl)"),
])
s=open('checks.lean').read()
s=s.replace("open Language.Forms (Form Pattern Program)","open Language.Forms (Form Pattern Program limitOf)")
open('checks.lean','w').write(s)
