/- Function types gone into, binder by binder: the kernel's `binder_entered`, `binder_domain`, `binders_entered` and `parameters_passed`. -/
import blocks
import stands
import shapes

namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

theorem Opens.later {before after : Hypotheses} {term rest : Term} {entered : List (Int × Term)} (h : Opens before term entered rest) (more : Later before after) : Opens after term entered rest := by
  induction h with
  | rest => exact .rest
  | binder known fresh _ ih => exact .binder (more known) (fresh.later more) ih
section
variable {hypotheses : Hypotheses} {term rest : Term} {entered : List (Int × Term)} {keys : List Int} {key : Int}
theorem Opens.spans (h : Opens hypotheses term entered rest) : term.spans = entered.length + rest.spans := by
  induction h with
  | rest => simp
  | binder _ _ _ ih => rw [Term.spans, ← spans_read, ih, List.length_cons]; omega
theorem Takes.spans {keys : List Int} (h : Takes world hypotheses term keys rest) : term.spans = keys.length + rest.spans := by
  induction h with
  | rest => simp
  | next _ _ _ ih => rw [Term.spans, ← spans_read, ih, List.length_cons]; omega
/-- A type gone into to its end, which is none of these variables: it ends in none of them. -/
theorem Opens.ends (h : Opens hypotheses term entered rest) : term.EndsFree key → rest.EndsFree key := by
  induction h with
  | rest => exact id
  | binder _ _ _ ih => exact fun ends => ih (by refine Term.EndsFree.placed ?_; exact ends)
theorem Takes.ends (h : Takes world hypotheses term keys rest) : term.EndsFree key → rest.EndsFree key := by
  induction h with
  | rest => exact id
  | next _ _ _ ih => exact fun ends => ih (by refine Term.EndsFree.placed ?_; exact ends)
theorem Takes.fixed (h : Takes world hypotheses term keys rest) : (∀ key ∈ keys, ¬ rest.EndsFree key) → term.Fixed keys.length := by
  induction h with
  | rest => intro _; cases ‹Term› <;> trivial
  | next _ _ next ih =>
    intro none
    exact ⟨fun ends => none _ List.mem_cons_self (next.ends ends.read), (ih fun key among => none key (List.mem_cons_of_mem _ among)).of_placed⟩

/-- A type whose parameters and binders are gone into, to an end that is no function type and none of the parameters, has just these, whatever is given for the parameters. -/
theorem Takes.counts {later : Hypotheses} {after : Term} (takes : Takes world hypotheses term keys after) (opens : Opens later after entered rest) (none : rest.spans = 0) (apart : ∀ key ∈ keys, rest ≠ .free key) :
    term.spans = keys.length + entered.length ∧ term.Fixed keys.length :=
  ⟨by rw [takes.spans, opens.spans, none, Nat.add_zero], takes.fixed fun key among ends => apart key among (ends_free (opens.ends ends) none)⟩
end
theorem Takes.of_sort {level : Level} {after : Term} (takes : Takes world hypotheses term keys after) (is : term = .sort level) : after = .sort level := by
  subst is; cases takes; rfl
theorem Opens.of_sort {level : Level} {final : Term} (opens : Opens hypotheses term entered final) (is : term = .sort level) : final = .sort level := by
  subst is; cases opens; rfl
/-- An object made since is seen as it is. -/
theorem Stands.sees_new {objects more : List Object} (h : Stands world types s objects) {address : Nat} {object : Object} (high : objects.length ≤ address) (there : (objects ++ more)[address]? = some object) : (s.seen (objects ++ more))[address]? = some object := by
  have : s.own address = false := by
    by_cases owned : s.own address = true
    · exact absurd (h.checking.inside _ (s.own_is.mp owned)) (by omega)
    · simpa using owned
  simp [Site.seen, hide, there, this]

/-! ### One binder -/

/-- A binder gone into, as the kernel keeps it: its domain, its variable, and what is inside. -/
def Gone (objects : List Object) (id : Int) (domain : Term) (inside : Term → Prop) (value : Value) : Prop := ∃ address x v w body, value = .object address ∧
  objects[address]? = some (.record "Entered" [("domain", x), ("variable", v), ("body", w)]) ∧ Held objects domain x ∧ Varies objects id v ∧ Held objects body w ∧ inside body
theorem Gone.seen {objects others : List Object} {id : Int} {domain : Term} {inside : Term → Prop} {value : Value} (sees : Sees objects others) (h : Gone objects id domain inside value) : Gone others id domain inside value :=
  let ⟨address, x, v, w, body, is, there, hx, hv, hw, holds⟩ := h; ⟨address, x, v, w, body, is, sees there (by nofun), hx.seen sees, hv.seen sees, hw.seen sees, holds⟩
/-- What `binder_entered` finds of a term. -/
def Inwards (world : World) (types : List Term) (term : Term) (types' : List Term) (objects : List Object) (value : Value) : Prop := (value = .nothing ∧ types' = types ∧ term.spans = 0) ∨ ∃ domain body id, term = .pi domain body ∧
  Gone objects id domain (· = body.read id) value ∧ typedBy types id = none ∧ typedBy types' id = some domain ∧ Fresh (typedBy types') id domain [body] ∧ Fit world types' 0 domain ∧ Fit world types' 0 (body.read id)
theorem binder_entered_comes {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "binder_entered (Checker, Term) -> Entered?") [.object s.checker, x] state (Comes world types s state (Inwards world types term)) := by
  have made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "Entered (Term, Term, Term) -> Entered") [a, b, c] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Entered" [("domain", a), ("variable", b), ("body", c)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  obtain ⟨shape, shaped, reads, -⟩ := held_reads hx
  have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term with
  | pi domain body =>
    obtain ⟨binder, y, z, rfl, hy, hz⟩ := shaped
    straight [reads]
    onward hypothesis_varies binder (state := State.mk _ _ _ _) (by exact h) (by exact hy) fits.1
    rintro v _ ⟨types1, objects1, rfl, since1, id, new, varies, free, known, fresh⟩
    straight []
    onward instantiated_comes (state := State.mk _ _ _ _) (by exact since1.stands) rfl (by exact hz.seen since1.sees) (by exact varies.held)
    rintro w _ ⟨types2, objects2, rfl, since2, hw⟩
    straight [↓made]
    have since3 := since2.stands.beside [.record "Entered" [("domain", y), ("variable", v), ("body", w)]]
    have since := since1.then (since2.then since3)
    have fresh := fresh [body] (by simpa using fits.2.known)
    exact ⟨_, since, .inr ⟨domain, body, id, rfl, ⟨_, y, v, w, _, rfl, since2.stands.sees_new (Nat.le_refl _) (by simp), hy.seen since.sees, varies.seen (since2.then since3).sees, hw.seen since3.sees, rfl⟩, new, (since2.then since3).extends known,
      fresh.later (since2.then since3).extends, since.fits fits.1, Fit.placed (values := [.free id]) (by simpa using (since2.then since3).fits free) (by simpa using since.fits fits.2)⟩⟩
  | _ =>
    first
      | (simp only [Shaped] at shaped; subst shaped; done)
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    exact ⟨types, .here h, .inl ⟨rfl, rfl, rfl⟩⟩
rests_on binder_entered_comes
/-- What the outermost binder takes. -/
theorem binder_domain_is {term : Term} {x : Value} {before : List Object} (state : State) (sees : Sees before state.objects) (hx : Held before term x) :
    Calls exported (key% "binder_domain (Term) -> Term?") [x] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ domain body, term = .pi domain body ∧ Held before domain value)) := by
  obtain ⟨shape, shaped, reads, -⟩ := held_reads hx
  have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term with
  | pi domain body =>
    obtain ⟨binder, y, z, rfl, hy, hz⟩ := shaped
    straight [reads]
    exact .inr hy
  | _ =>
    first
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
rests_on binder_domain_is

/-! ### All of them -/

optional_words entered "Entered"
list_words entered_list "Entered"
list_joined entered_list "Entered"
/-- How many function types stand one in another, each the result of the one before. -/
def Term.pis : Term → Nat
  | .pi _ body => body.pis + 1
  | _ => 0
theorem pis_read {id : Int} {term : Term} : ∀ {depth}, (term.placed [.free id] depth).pis = term.pis := by
  induction term with
  | pi a b _ ih => intro depth; simp only [Term.placed, Term.pis, ih]
  | bound index => intro depth; simp only [Term.placed]; split <;> (try split) <;> first | rfl | simp_all [Term.pis]
  | _ => intro depth; simp only [Term.placed, Term.pis]
/-- The binders gone into, in a list, each made since these variables. -/
def AllGone (world : World) (types types' : List Term) (objects : List Object) (entered : List (Int × Term)) (list : Nat) : Prop := ∃ items, objects[list]? = some (.list items) ∧ items.length = entered.length ∧
  (∀ (place : Nat) one, entered[place]? = some one → ∃ item, items[place]? = some item ∧ Gone objects one.1 one.2 (fun _ => True) item) ∧
  (entered.map (·.1)).Nodup ∧ ∀ one ∈ entered, typedBy types one.1 = none ∧ typedBy types' one.1 = some one.2 ∧ Fit world types' 0 one.2
/-- What `binders_entered` finds of a term. -/
def Within (world : World) (types : List Term) (term : Term) (types' : List Term) (objects : List Object) (value : Value) : Prop := ∃ entered rest address list w, value = .object address ∧
  objects[address]? = some (.record "Binders" [("entered", .object list), ("rest", w)]) ∧ Held objects rest w ∧ Fit world types' 0 rest ∧ Opens (typedBy types') term entered rest ∧ rest.spans = 0 ∧ AllGone world types types' objects entered list
theorem binders_entered_comes : ∀ (count : Nat) {types : List Term} {term : Term} {x : Value} {state : State}, term.pis = count → Stands world types s state.objects → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls exported (key% "binders_entered (Checker, Term) -> Binders") [.object s.checker, x] state (Comes world types s state (Within world types term)) := by
  have made (a b : Value) (state : State) (post : Post) : Calls exported (key% "Binders (list<Entered>, Term) -> Binders") [a, b] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Binders" [("entered", a), ("rest", b)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  intro count
  induction count using Nat.strongRecOn with | _ count ih => ?_
  intro types term x state counted h hx fits
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward binder_entered_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) fits
  rintro inside _ ⟨types1, objects1, rfl, since1, ⟨rfl, rfl, bare⟩ | ⟨domain, body, id, rfl, gone, new, known, fresh, fits1, fits2⟩⟩
  · straight [↓entered_absent.calls, ↓made]
    have since2 := since1.stands.beside [.list [], .record "Binders" [("entered", .object objects1.length), ("rest", x)]]
    have since := since1.then since2
    exact ⟨_, by simpa using since, [], term, _, objects1.length, x, rfl, by simpa using since1.stands.sees_new (more := [.list [], .record "Binders" [("entered", .object objects1.length), ("rest", x)]]) (address := objects1.length + 1) (by omega) (by simp), by simpa using hx.seen since.sees, since.fits fits, .rest, bare,
      [], by simpa using since1.stands.sees_new (more := [.list [], .record "Binders" [("entered", .object objects1.length), ("rest", x)]]) (Nat.le_refl _) (by simp), rfl, by simp, by simp, by simp⟩
  obtain ⟨address, y, v, w, _, rfl, there, hy, varies, hw, rfl⟩ := gone
  have parts := fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals objects1 state.world) name rfl
  straight [↓(entered_there _).calls, parts, List.lookup, Object.fields]
  onward ih body.pis (by rw [← counted]; exact Nat.lt_succ_self _) (state := State.mk _ _ _ _) pis_read (by exact since1.stands) (by exact hw) fits2
  rintro inner _ ⟨types2, objects2, rfl, since2, entered, rest, address', list, w', rfl, there', hw', fits', opens, bare, items, listed, long, all, apart, news⟩
  have parts := fun name locals => part_is (hide_sees (since2.sees there (by nofun)) (by nofun)) (State.mk locals state.globals objects2 state.world) name rfl
  have parts' := fun more name locals => part_is (kept more (hide_sees there' (by nofun))) (State.mk locals state.globals (objects2 ++ more) state.world) name rfl
  straight [parts, parts' [.list [.object address]], List.lookup, Object.fields]
  onward entered_list_joined (a := objects2.length) (items := [.object address]) (State.mk _ _ (objects2 ++ [.list [.object address]]) _) (by simp) (by exact kept _ (hide_sees listed (by nofun)))
  rintro whole _ ⟨more, out, rfl, rfl, high, joined⟩
  have parts' := fun name locals => part_is (kept more (kept [.list [.object address]] (hide_sees there' (by nofun)))) (State.mk locals state.globals (objects2 ++ [.list [.object address]] ++ more) state.world) name rfl
  straight [parts', List.lookup, Object.fields, ↓made]
  have since3 := since2.stands.beside (.list [.object address] :: (more ++ [.record "Binders" [("entered", .object out), ("rest", w')]]))
  have since := since1.then (since2.then since3)
  have apart_ : ∀ one ∈ entered, one.1 ≠ id := by
    rintro one within rfl
    exact absurd known (by rw [(news one within).1]; nofun)
  have unseen : ∀ one ∈ entered, typedBy types one.1 = none := by
    intro one within
    rcases before : typedBy types one.1 with _ | type
    · rfl
    · exact absurd (since1.extends before) (by rw [(news one within).1]; nofun)
  refine ⟨_, by simpa using since, (id, domain) :: entered, rest, objects2.length + 1 + more.length, out, w', by simp <;> omega, ?_, by simpa using hw'.seen since3.sees, since3.fits fits',
    .binder ((since2.then since3).extends known) (fresh.later (since2.then since3).extends) (opens.later since3.extends), bare, .object address :: items, ?_, by simp [long], ?_, ?_, ?_⟩
  · simpa using since2.stands.sees_new (more := .list [.object address] :: (more ++ [.record "Binders" [("entered", .object out), ("rest", w')]])) (address := objects2.length + 1 + more.length) (object := .record "Binders" [("entered", .object out), ("rest", w')]) (by omega) (by
      rw [show objects2.length + 1 + more.length = (objects2 ++ Object.list [.object address] :: more).length by simp <;> omega]
      simpa using List.getElem?_concat_length (l := objects2 ++ Object.list [.object address] :: more) (a := Object.record "Binders" [("entered", .object out), ("rest", w')]))
  · have := since2.stands.sees_new (more := .list [.object address] :: (more ++ [.record "Binders" [("entered", .object out), ("rest", w')]])) (address := out) (object := .list (.object address :: items)) (by simp at high; omega) (by
      have := kept [Object.record "Binders" [("entered", .object out), ("rest", w')]] joined
      simpa using this)
    simpa using this
  · intro place one at_
    cases place with
    | zero =>
      obtain rfl : (id, domain) = one := by simpa using at_
      exact ⟨_, rfl, by simpa using Gone.seen (inside := fun _ => True) (since2.then since3).sees (⟨_, y, v, w, _, rfl, there, hy, varies, hw, trivial⟩ : Gone _ id domain (fun _ => True) (.object address))⟩
    | succ place =>
      obtain ⟨item, is, gone⟩ := all place one (by simpa using at_)
      exact ⟨item, by simpa using is, by simpa using gone.seen since3.sees⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun one within is => apart_ one within is, apart⟩
  · intro one within
    rcases List.mem_cons.mp within with rfl | within
    · exact ⟨new, (since2.then since3).extends known, (since2.then since3).fits fits1⟩
    · exact ⟨unseen one within, since3.extends (news one within).2.1, since3.fits (news one within).2.2⟩
rests_on binders_entered_comes
end Language.Kernel
