from fixr_edit import edit, K
import re
t=(K/"varied.lean").read_text()
t=t.replace("""      (ComesBeside world types s held state fun types' objects value => ∃ keys, keys.length = block.types.length ∧ Variables objects keys value ∧ Stood types block keys types') := by""","""      (Kept world types s held state (Standing types block) block.types.length) := by""")
t=t.replace("  refine Calls.beside_so (families_entered (depth := 0) (Standing types block) .lasts h listed ⟨[], rfl, by simp, by simp, by simp⟩ ?_) ?_\n  · rintro","  rw [← long]\n  refine families_entered_kept (depth := 0) (Standing types block) .lasts h listed ⟨[], rfl, by simp, by simp, by simp⟩ ?_\n  · rintro")
i=t.index("  · rintro types' objects value - - ⟨out, results"); j=t.index("rests_on variables_supposed")
t=t[:i]+t[j:]
(K/"varied.lean").write_text(t)
t=(K/"given_types.lean").read_text()
i=t.index("/-- A case read over terms for the block's types. -/\ntheorem types_given_goes")
t=t[:i]+'''/-- A term is read over what a list holds, whatever was made since. -/
def Fills (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (values : List Term) (list : Value) : Prop :=
  ∀ (callee : Term) (c : Value) (types' : List Term) (news : List (Nat × Object)) (now : State), 0 < values.length → Beside world types' s (news ++ held) now.objects → Sees ((s.by held).seen state.objects) ((s.by (news ++ held)).seen now.objects) → Held ((s.by (news ++ held)).seen now.objects) callee c →
    Calls exported (key% "after_arguments (Term, list<Term>) -> Term") [c, list] now (ComesBeside world types' s (news ++ held) now fun _ objects made => Held objects ((callee.under values.length).placed values 0) made)
theorem AllHeld.fills {values : List Term} {list : Value} {held : List (Nat × Object)} {state : State} (closed : ∀ value ∈ values, value.loose = 0) (hv : AllHeld ((s.by held).seen state.objects) values list) : Fills world types s held state values list :=
  fun _ _ _ _ _ _ h sees hc => h.given_all closed hc (hv.seen sees)
/-- A term keeps none of its parts in a list of objects, so it is one where such a list is hidden. -/
theorem Held.aside {objects others : List Object} {term : Term} {value : Value} (sees : ∀ {address object}, objects[address]? = some object → object ≠ .hidden → (∀ first rest, object ≠ .list (.object first :: rest)) → others[address]? = some object) (h : Held objects term value) : Held others term value := by
  have levels {list : Nat} {levels : List Level} (there : objects[list]? = some (.list (levels.map Level.held))) := sees there (by nofun) (by rintro first rest is; cases levels with | nil => cases is | cons level _ => cases level <;> simp [Level.held] at is)
  have limbs {list : Nat} {limbs : List Int} (there : objects[list]? = some (.list (limbs.map .int))) := sees there (by nofun) (by rintro first rest is; cases limbs <;> simp at is)
  induction term generalizing value with
  | bound | free | sort | numeral | quoted => obtain ⟨a, s, n, rfl, there, h⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), h⟩
  | constant => obtain ⟨a, s, n, rfl, there, name, list, h, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), name, list, h, levels items⟩
  | large => obtain ⟨a, s, n, rfl, there, number, list, h, record, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), number, list, h, sees record (by nofun) (by nofun), limbs items⟩
  | projection _ _ _ ih =>
    obtain ⟨a, s, n, rfl, there, x, y, h, ⟨owner, name, list, hash, among, rfl, record, items⟩, hy⟩ := Held.is.mp h
    exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), x, y, h, ⟨owner, name, list, hash, among, rfl, sees record (by nofun) (by nofun), levels items⟩, ih hy⟩
  | apply _ _ ih jh => obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), x, y, h, ih hx, jh hy⟩
  | lambda _ _ ih jh | pi _ _ ih jh => obtain ⟨a, s, n, rfl, there, b, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), b, x, y, h, ih hx, jh hy⟩
  | letIn _ _ _ ih jh kh => obtain ⟨a, s, n, rfl, there, b, x, y, z, h, hx, hy, hz⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), b, x, y, z, h, ih hx, jh hy, kh hz⟩
/-- The variables of a list that changes later fill a term too, and the term made holds nothing of the list. -/
theorem variables_fill {keys : List Int} {items : List Value} {T : Nat} {held : List (Nat × Object)} {state : State} (long : items.length = keys.length)
    (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies ((s.by ((T, .list items) :: held)).seen state.objects) key item) : Fills world types s ((T, .list items) :: held) state (keys.map .free) (.object T) := by
  intro callee c types' news now some_ h sees hc
  let own := (s.by (news ++ (T, .list items) :: held)).own
  let open_ (address : Nat) : Bool := own address && address != T
  have there : now.objects[T]? = some (.list items) := h.is (by simp)
  have shows : Sees (hide own now.objects) (hide open_ now.objects) := fun at_ shown => let ⟨out, is⟩ := hidden_at at_ shown; shown_at is (by simp [open_, out])
  have varied : AllHeld (hide open_ now.objects) (keys.map .free) (.object T) := by
    refine ⟨T, items, rfl, shown_at there (by simp [open_]), by simpa using long, fun place term is => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at is
    obtain ⟨key, is, rfl⟩ := is
    obtain ⟨item, at_, varies⟩ := each place key is
    exact ⟨item, at_, (varies.seen (sees.then shows)).held⟩
  refine (Calls.among (after_arguments_is (now.hiding open_) (by simp [Term.loose]) (hc.seen shows) varied) (fun sees held => held.seen sees) fun address is => ?_).then ?_
  · exact h.stands.checking.inside address ((Site.own_is).mp (by simp only [open_, Bool.and_eq_true] at is; exact is.1))
  rintro _ _ ⟨value, more, rfl, rfl, is⟩
  obtain ⟨since, still⟩ := h.makes more
  refine ⟨types', _, rfl, since, still, is.aside fun {address object} at_ shown no => ?_⟩
  obtain ⟨out, at_⟩ := hidden_at at_ shown
  refine shown_at at_ ?_
  rcases Nat.decEq address T with other | rfl
  · simpa [open_, other] using out
  · obtain rfl : object = .list items := Option.some.inj (at_.symm.trans (still.is (by simp)))
    obtain ⟨item, item_at, _, rfl, _⟩ := each 0 _ (List.getElem?_eq_getElem (by simpa using some_))
    cases items with
    | nil => simp at item_at
    | cons first rest => obtain rfl : first = _ := by simpa using item_at
                         exact absurd rfl (no _ _)
/-- A case read over terms for the block's types. -/
theorem types_given_goes {given : List Term} {held : List (Nat × Object)} {block : WrittenBlock} {w list : Value} {state : State} (h : Beside world types s held state.objects) (writes : Writes ((s.by held).seen state.objects) block w)
    (fills : Fills world types s held state given list) (long : given.length = block.types.length) :
    Calls exported (key% "types_given (InductiveBlock, list<Term>) -> InductiveBlock") [w, list] state (ComesBeside world types s held state fun _ objects value => Writes objects (block.turned (block.given · given)) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending cases_mapped_goes (g := (block.given · given)) (state := State.mk _ _ _ _) h writes (by
    rintro type among case - x types' news ⟨locals, _, _, _⟩ h' rfl rfl grown sees hx
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    ending fills case x _ _ (State.mk _ _ _ _) (by rw [long]; exact List.length_pos_of_mem among) h' (by exact sees) (by exact hx)
    rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
    exact ⟨types1, objects1, rfl, since1, h1, by rw [long] at is; exact is⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact ⟨types1, objects1, rfl, since1, h1, is⟩
rests_on types_given_goes
rests_on variables_fill
end Language.Kernel
'''
(K/"given_types.lean").write_text(t)
