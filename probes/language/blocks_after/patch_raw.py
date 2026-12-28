from pathlib import Path
K=Path(__file__).parent/"knot"
def patch(name,changes):
    path=K/f"{name}.lean"; text=path.read_text()
    for old,new,*count in changes:
        n=count[0] if count else 1
        assert text.count(old)==n,(name,old[:90],text.count(old))
        text=text.replace(old,new)
    path.write_text(text)
patch("enlarged",[
("\n/-- What stands of the block and the types added for its containers:","""
/-- A term that names no variable of a type added, unless a parameter is that variable. -/
def Nesting.Raw (nesting : Nesting) (term : Term) : Prop := ∀ key ∈ term.frees, key ∈ nesting.added.map (·.1) → key ∈ nesting.parameters.map (·.1)
theorem Nesting.Raw.part {nesting : Nesting} {term part : Term} (raw : nesting.Raw term) (within : ∀ key, key ∈ part.frees → key ∈ term.frees) : nesting.Raw part := fun key at_ => raw key (within key at_)
/-- A type added later has a variable that was new then, so what was known before does not name it. -/
theorem Nesting.Raw.later {nesting nesting' : Nesting} {term : Term} (raw : nesting.Raw term) (known : term.Known types) (grows : nesting.Grows (typedBy types) nesting') : nesting'.Raw term := by
  obtain ⟨more, rfl, new⟩ := grows
  intro key at_ is
  rw [List.map_append] at is
  rcases List.mem_append.mp is with is | is
  · exact raw key at_ is
  · obtain ⟨one, among, rfl⟩ := List.mem_map.mp is
    obtain ⟨type, known⟩ := known _ at_
    rw [new one among] at known; cases known
theorem Nesting.Raw.read {nesting : Nesting} {body : Term} {key : Int} (raw : nesting.Raw body) (outside : key ∉ nesting.scope) : nesting.Raw (body.read key) := fun other at_ is => by
  rcases frees_placed_all at_ with at_ | ⟨value, among, at_⟩
  · exact raw other at_ is
  · obtain rfl := List.mem_singleton.mp among
    obtain rfl := List.mem_singleton.mp at_
    exact absurd (List.mem_append_right _ (List.mem_append_right _ is)) outside

/-- What stands of the block and the types added for its containers:"""),
("Solid world types 0 one.2 ∧ nesting.Contains world one.2\n","Solid world types 0 one.2 ∧ nesting.Contains world one.2\n  raw : ∀ one ∈ nesting.parameters ++ nesting.added, nesting.Raw one.2\n"),
("  contains := fun one among => (h.contains one among).imp_left since.solid\n","  contains := fun one among => (h.contains one among).imp_left since.solid\n  raw := h.raw\n"),
("    (copies : nesting.Copies world (typedBy types) (nesting.added.length < done) container type) :\n","    (copies : nesting.Copies world (typedBy types) (nesting.added.length < done) container type) (raw : nesting.Raw container) :\n"),
("by simp [h.count], fun one among => ?_, fun place","by simp [h.count], fun one among => ?_, fun one among => ?_, fun place"),
("exact ⟨since.solid fits, contains.later grows⟩\n","""exact ⟨since.solid fits, contains.later grows⟩
  · rcases List.mem_append.mp among with among' | among'
    · exact (h.raw one (List.mem_append_left _ among')).later (h.parameters one among').2.fit.known grows
    · rcases List.mem_append.mp among' with among' | among'
      · exact (h.raw one (List.mem_append_right _ among')).later (h.contains one among').1.fit.known grows
      · obtain rfl := List.mem_singleton.mp among'; exact raw.later fits.fit.known grows
"""),
("(contains : nesting.Contains world container) (fits : Solid world types 0 container) :\n    Calls","(contains : nesting.Contains world container) (fits : Solid world types 0 container) (raw : nesting.Raw container) :\n    Calls"),
("header_fits cases_fit (is ▸ copies)\n","header_fits cases_fit (is ▸ copies) raw\n"),
])
part="(raw.part fun _ at_ => by simp [Term.frees, at_])"
def later(fits,now): return f"((raw.part fun _ at_ => by simp [Term.frees, at_]).later {fits}.fit.known {now}.grows)"
patch("replacing",[
("Solid world types 0 term → Calls program key [x] state (Replaced","Solid world types 0 term → nesting.Raw term → Calls program key [x] state (Replaced"),
("(domain_fits : Solid world types 0 domain) (fits : Solid world types 1 body) :\n    Calls (checking depth) (key% \"body_read","(domain_fits : Solid world types 0 domain) (fits : Solid world types 1 body) (raw : nesting.Raw body) :\n    Calls (checking depth) (key% \"body_read"),
("(since2.solid (since1.solid fits)))).then ?_","(since2.solid (since1.solid fits))) (raw.read fun is => let ⟨_, known⟩ := undone.stood.typed is; by rw [new] at known; cases known)).then ?_"),
("(fits : Solid world types₁ 0 term) : Calls program key [x]","(fits : Solid world types₁ 0 term) (raw : nesting₁.Raw term) : Calls program key [x]"),
("(by rw [now.only.by]; exact hx) fits).so","(by rw [now.only.by]; exact hx) fits raw).so"),
("Solid world types 1 body → Calls program","Solid world types 1 body → nesting.Raw body → Calls program"),
("(fits : Solid world types₁ 1 body) :\n","(fits : Solid world types₁ 1 body) (raw : nesting₁.Raw body) :\n"),
("(by rw [now.only.by]; exact hy) domain_fits fits).so","(by rw [now.only.by]; exact hy) domain_fits fits raw).so"),
("(fits : Solid world types 0 term) :\n    Calls (checking depth) rebuilds%","(fits : Solid world types 0 term) (raw : nesting.Raw term) :\n    Calls (checking depth) rebuilds%"),
("start rfl hf fits.1\n","start rfl hf fits.1 "+part+"\n",4),
("start rfl hg fits.2\n","start rfl hg fits.2 "+part+"\n"),
("now1 rfl (hg.seen since1.sees) (since1.solid fits.2)\n","now1 rfl (hg.seen since1.sees) (since1.solid fits.2) "+later("fits.2","now1")+"\n"),
("fit1 (since1.solid fits.2)\n","fit1 (since1.solid fits.2) "+later("fits.2","now1")+"\n",2),
("(since1.solid fits.2.1)\n","(since1.solid fits.2.1) "+later("fits.2.1","now1")+"\n"),
("(since2.solid (since1.solid fits.2.2))\n","(since2.solid (since1.solid fits.2.2)) "+later("fits.2.2","now2")+"\n"),
("(fits : Solid world types 0 term) :\n    Calls (checking depth) (key% \"rebuilt","(fits : Solid world types 0 term) (raw : nesting.Raw term) :\n    Calls (checking depth) (key% \"rebuilt"),
("h undone hx hy domain_fits fits => ?_)","h undone hx hy domain_fits fits raw => ?_)"),
("(state := State.mk _ _ _ _) h undone hx fits\n  · refine","(state := State.mk _ _ _ _) h undone hx fits raw\n  · refine"),
("h undone hx hy domain_fits fits\n","h undone hx hy domain_fits fits raw\n"),
("Solid world types 0 term → Calls (checking depth) (key% \"replaced","Solid world types 0 term → nesting.Raw term → Calls (checking depth) (key% \"replaced"),
("intro types held nesting plain term x state h undone hx fits\n","intro types held nesting plain term x state h undone hx fits raw\n"),
("(ih depth' (by omega)).2 (state := State.mk _ _ _ _) h undone hx fits\n","(ih depth' (by omega)).2 (state := State.mk _ _ _ _) h undone hx fits raw\n"),
("x state} h undone hx fits => ?_⟩","x state} h undone hx fits raw => ?_⟩"),
("(by exact hx2) fits2\n","(by exact hx2) fits2 raw\n"),
("(by exact container_) contains container_fits\n","(by exact container_) contains container_fits (raw.part fun _ at_ => frees_applied.mpr (.inl at_))\n"),
])
patch("restating",[
("  becomes : Nesting → Hypotheses → α → α → Prop\n","  becomes : Nesting → Hypotheses → α → α → Prop\n  raw : Nesting → α → Prop\n"),
("becomes nesting' after one made\n/-- It became","becomes nesting' after one made\n  kept : ∀ {nesting nesting' types one}, raw nesting one → fits types one → nesting.Grows (typedBy types) nesting' → raw nesting' one\n/-- It became"),
("kind.fits types one → Calls program","kind.fits types one → kind.raw nesting one → Calls program"),
("  copies := fun place one type at_ at_' => (h.copies place one type at_ at_').imp more","  raw := h.raw\n  copies := fun place one type at_ at_' => (h.copies place one type at_ at_').imp more"),
("(fits : ∀ one ∈ all, kind.fits types one) : AsksAltering","(fits : ∀ one ∈ all, kind.fits types one) (raw : ∀ one ∈ all, kind.raw nesting one) : AsksAltering"),
("(kind.still later (fits one (List.mem_of_getElem? one_is)))).then","(kind.still later (fits one (List.mem_of_getElem? one_is))) (kind.kept (raw one (List.mem_of_getElem? one_is)) (fits one (List.mem_of_getElem? one_is)) grows)).then"),
("  later := Restated.later\n","  later := Restated.later\n  raw := Nesting.Raw\n  kept := fun raw fits grows => raw.later fits.fit.known grows\n"),
("(fits : Solid world types 0 case) :\n","(fits : Solid world types 0 case) (raw : nesting.Raw case) :\n"),
("(by exact inside_.seen since3.sees) inside_fits\n","""(by exact inside_.seen since3.sees) inside_fits (fun key at_ is => by
    rcases frees_placed_all at_ with at_ | ⟨value, among, at_⟩
    · exact raw key (frees_under at_) is
    · obtain ⟨key', keyed, rfl⟩ := List.mem_map.mp among
      obtain rfl := List.mem_singleton.mp at_
      exact keyed)
"""),
("(each place case case' at_ at_').later grows more⟩\n","(each place case case' at_ at_').later grows more⟩\n  raw := fun nesting type => ∀ case ∈ type.cases, nesting.Raw case\n  kept := fun raw fits grows case among => (raw case among).later (fits.2 case among).fit.known grows\n"),
("(fits : (familyKind world).fits types type) :\n","(fits : (familyKind world).fits types type) (raw : ∀ case ∈ type.cases, nesting.Raw case) :\n"),
("intro types held nesting plain one x state h undone hx fits\n","intro types held nesting plain one x state h undone hx fits raw\n"),
("(by exact hx) (by exact fits)\n","(by exact hx) (by exact fits) raw\n"),
("⟨count, each⟩ fits.2\n","⟨count, each⟩ fits.2 raw\n"),
])
patch("unwinding",[
("/-! ### One added type more is read -/\n","""/-! ### One added type more is read -/

theorem frees_over {function : Bool} {body : Term} {id : Int} {entered : List (Int × Term)} (at_ : id ∈ (Term.over function entered body).frees) : id ∈ body.frees ∨ ∃ one ∈ entered, id ∈ one.2.frees := by
  induction entered with
  | nil => exact .inl at_
  | cons one rest ih =>
    have : id ∈ one.2.frees ∨ id ∈ ((Term.over function rest body).enclosed one.1 false 0).frees := by cases function <;> simpa [Term.over, Term.frees] using at_
    rcases this with is | is
    · exact .inr ⟨one, List.mem_cons_self, is⟩
    · exact (ih (frees_enclosed is).1).imp_right fun ⟨other, among, is⟩ => ⟨other, List.mem_cons_of_mem _ among, is⟩
/-- The cases of an added type that is not yet read are its container's, so they name no more than that does. -/
theorem Nesting.Stood.unread (h : nesting.Stood world types block plain done) (whole : world.Whole) {type : WrittenType} (at_ : plain[done]? = some type) : ∀ case ∈ type.cases, nesting.Raw case := by
  intro case among key named is
  obtain ⟨one, one_at⟩ : ∃ one, nesting.added[done]? = some one := ⟨_, List.getElem?_eq_getElem (by rw [← h.count]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
  obtain ⟨id, levels, args, owner, family, declared, container, -, -, -, -, -, long, each⟩ := (h.copies done one type one_at at_).2
  obtain ⟨place, case_at⟩ := List.getElem?_of_mem among
  obtain ⟨old, old_at⟩ : ∃ old, family.cases[place]? = some old := ⟨_, List.getElem?_eq_getElem (by rw [← long]; exact (List.getElem?_eq_some_iff.mp case_at).1)⟩
  obtain ⟨made, declares, -, raw⟩ := each place old case old_at case_at
  rw [raw (Nat.lt_irrefl _)] at named
  rcases frees_over named with named | ⟨parameter, inside, named⟩
  · rcases frees_placed_all named with named | ⟨arg, inside, named⟩
    · have named := frees_under named
      rw [frees_given] at named
      obtain ⟨_, known⟩ := (whole.types _ _ declares).known _ named
      simp [typedBy] at known
    · exact h.raw one (List.mem_append_right _ (List.mem_of_getElem? one_at)) key (by rw [container]; exact frees_applied.mpr (.inr ⟨arg, inside, named⟩)) is
  · exact h.raw parameter (List.mem_append_left _ inside) key named is
rests_on Nesting.Stood.unread
"""),
("  contains := h.contains\n","  contains := h.contains\n  raw := h.raw\n"),
("intro types held nesting plain one x state h undone hx fits\n","intro types held nesting plain one x state h undone hx fits raw\n"),
("(by exact hx) (by exact fits)\n","(by exact hx) (by exact fits) raw\n"),
("⟨item, is, writes.seen sees0⟩⟩ fits\n","⟨item, is, writes.seen sees0⟩⟩ fits (fun type _ case _ key _ is => by simp at is)\n"),
("(now2.undone.stood.fits type (List.mem_of_getElem? type_at))\n","(now2.undone.stood.fits type (List.mem_of_getElem? type_at)) (now2.undone.stood.unread whole type_at)\n"),
])
patch("inducting",[("  contains := by simp\n  copies","  contains := by simp\n  raw := fun one _ key _ is => by simp at is\n  copies")])
# what contained_back needs
p=K/"motives.lean"; t=p.read_text()
