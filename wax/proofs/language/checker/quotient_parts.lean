/- `quotient_parts`: the four declarations of the quotients, with the types they are meant to have. -/
import quotient_building
import equality_shape
import together
import licensing
import mapping
import recursors_all
import recursors_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

theorem binders_seen {objects others : List Object} {all : List (Int × Term)} {value : Value} (sees : Sees objects others) (each : Each objects (Binding objects) all value) : Each others (Binding others) all value :=
  each.seen sees fun _ _ is => is.seen sees

open Lean Elab Tactic Meta in
/-- Whatever is known of the objects and the variables' types is known after a step too. -/
elab "onto " since:ident : tactic => do
  let names ← withMainContext do
    (← getLCtx).foldlM (init := #[]) fun names one => do
      if one.isImplementationDetail || one.userName.hasMacroScopes || one.userName == since.getId || !(← isProp one.type) then return names
      if (← instantiateMVars one.type).isAppOf ``Since then return names
      return names.push one.userName
  for name in names do
    let fact := mkIdent name
    let kind ← withMainContext do return (← instantiateMVars (← getLocalDeclFromUserName name).type).getAppFn.constName?
    if kind == some ``Each then evalTactic (← `(tactic| first | replace $fact := binders_seen ($since).sees $fact | skip))
    else if kind != some ``Gives then evalTactic (← `(tactic| first
      | replace $fact := ($fact).seen ($since).sees
      | replace $fact := ($fact).later ($since).extends
      | replace $fact := ($since).fits $fact
      | replace $fact := ($since).extends $fact
      | replace $fact := ($since).sees $fact (by nofun)
      | skip))

macro "parts% " name:str place:(num)? : term => match place with
  | some place => `(variable% $name $place ∈ "quotient_parts (Environment, Term, list<int>) -> list<Declaration>")
  | none => `(variable% $name ∈ "quotient_parts (Environment, Term, list<int>) -> list<Declaration>")

/-- The levels of the quotients' parts, kept once. -/
def LevelsKept (objects : List Object) (shared : List (String × Value)) : Prop := ∃ address, shared.lookup (shared% "QUOTIENT_LEVELS () -> list<text>" ∈ "QUOTIENT_LEVELS () -> list<text>") = some (.object address) ∧ objects[address]? = some (.list [.text "u", .text "v"])
/-- The names of the int's two cases, kept once. -/
def CasesKept (objects : List Object) (shared : List (String × Value)) : Prop := ∃ address, shared.lookup (shared% "INT_CASES () -> list<text>" ∈ "INT_CASES () -> list<text>") = some (.object address) ∧ objects[address]? = some (.list [.text "natural", .text "negative"])
/-- The lists of names an environment asks for. -/
def ListsKept (objects : List Object) (shared : List (String × Value)) : Prop := LevelsKept objects shared ∧ CasesKept objects shared
theorem ListsKept.seen {objects others : List Object} {shared : List (String × Value)} (sees : Sees objects others) (h : ListsKept objects shared) : ListsKept others shared :=
  let ⟨⟨a, a_is, a_there⟩, b, b_is, b_there⟩ := h; ⟨⟨a, a_is, sees a_there (by nofun)⟩, b, b_is, sees b_there (by nofun)⟩

/-- A declaration of a part of the quotients. -/
theorem part_readied {objects : List Object} {address : Nat} {name : String} {names : List String} {levels x part : Value} {type : Term} {kind : Kind} (there : objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", levels), ("type", x), ("kind", .case (case% "Quotient") [part])]))
    (named : Items objects (names.map .text) levels) (hx : Held objects type x) (kinded : Kinded objects (.case (case% "Quotient") [part]) kind) : Readied objects (⟨names, type, kind⟩, none) (.object address) :=
  ⟨⟨address, name, levels, x, _, rfl, there, named, hx, kinded⟩, fun _ _ bare => ⟨address, .text name, levels, x, .case (case% "Quotient") [part], rfl, there, fun facts same => absurd (Value.case.inj same).1 (by decide), fun _ => bare⟩⟩

set_option hygiene false in
/-- What the last step gave holds from now on. -/
macro "advance" : tactic => `(tactic| (onto since1; replace since := since.then since1; clear h; have h := h1; clear h1 since1))
set_option hygiene false in
macro "entering " name:str hx:term:max fits:term:max " as " x:ident id:ident known:ident bound:ident : tactic => `(tactic| (
  onward Beside.enters_local $name (state := State.mk _ _ _ _) (by exact h) (by exact $hx) $fits
  rintro $x _ ⟨types1, objects1, rfl, since1, h1, $id, new, $bound, -, $known, -⟩
  have more_ : Later (typedBy _) (typedBy types1) := since1.extends
  replace apart := KeysApart.next apart more_ new $known
  clear new more_
  onto since1
  replace since := since.then since1
  clear h; have h := h1; clear h1 since1))
set_option hygiene false in
macro "making " made:term:max " as " x:ident hx:ident : tactic => `(tactic| (
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h) (fun sees => by exact $made)
  rintro $x _ ⟨types1, objects1, rfl, since1, h1, $hx⟩
  advance))
set_option hygiene false in
/-- A binder's variable, now. -/
macro "reading " bound:ident " as " reads:ident hx:ident : tactic => `(tactic| (obtain ⟨_, $reads, $hx⟩ := Binding.reads $bound; dsimp only at $hx:ident))
set_option hygiene false in
macro "listing " each:term:max " as " x:ident : tactic => `(tactic| (obtain ⟨since1, h1, $x⟩ := Beside.lists_binders h $each; (try simp only [List.length_append, List.length_singleton] at $x:ident); advance))
set_option hygiene false in
macro "listing_terms " each:term:max " as " x:ident : tactic => `(tactic| (obtain ⟨since1, h1, $x⟩ := Beside.lists_terms h $each; (try simp only [List.length_append, List.length_singleton] at $x:ident); advance))
set_option hygiene false in
/-- The function type over these binders. -/
macro "over " hx:term:max binders:term:max " as " x:ident hy:ident : tactic => `(tactic| (
  onward pis_goes (state := State.mk _ _ _ _) (by exact h) (by exact $hx) (by exact $binders)
  rintro $x _ ⟨types1, objects1, rfl, since1, h1, $hy⟩
  advance))
set_option hygiene false in
/-- An id of those given. -/
macro "given_id " place:num : tactic => `(tactic| (
  onward int_list_item $place (State.mk _ _ _ _) (by exact hide_sees ids_there (by nofun))
  rintro _ _ ⟨rfl, -, at_⟩
  obtain rfl := Option.some.inj (at_ (by omega)).symm
  clear at_))
set_option hygiene false in
/-- One list of the level that all four have. -/
macro "one_level " level:term:max " as " x:ident : tactic => `(tactic| (obtain ⟨since1, h1, $x⟩ := Beside.makes_one h (.list [Level.held $level]) (by nofun); (try simp only [List.length_append, List.length_singleton] at $x:ident); advance))
set_option hygiene false in
/-- The keys at these places are apart. -/
macro "apart% " places:term:max : term => `(KeysApart.pick apart $places (by decide))
set_option hygiene false in
/-- The one level's name, from the kept list of both. -/
macro "level_name" : tactic => `(tactic| (
  refine (levels_read _ _).mpr ?_
  straight []
  onward text_list_item 1 (State.mk _ _ _ _) (by exact hide_sees levels_there (by nofun))
  rintro _ _ ⟨rfl, -, at_⟩
  obtain rfl := Option.some.inj (at_ (by omega)).symm
  clear at_
  straight []
  obtain ⟨since1, h1, name⟩ := Beside.makes_one h (.list [.text "u"]) (by nofun)
  advance))
/-- The record of a part, made. -/
theorem part_goes {state : State} (h : Beside world types s held state.objects) {name : String} {names : List String} {levels x part : Value} {type : Term} {kind : Kind} (named : Items ((s.by held).seen state.objects) (names.map .text) levels)
    (hx : Held ((s.by held).seen state.objects) type x) (kinded : ∀ objects, Kinded objects (.case (case% "Quotient") [part]) kind) :
    Calls exported (key% "Declaration (text, list<text>, Term, DeclarationKind) -> Declaration") [.text name, levels, x, .case (case% "Quotient") [part]] state
      (ComesBeside world types s held state fun _ objects value => Readied objects (⟨names, type, kind⟩, none) value) := by
  refine (declaration_makes _ _ _ _ _ _).mpr ?_
  obtain ⟨since1, h1, there⟩ := h.makes_one (.record "Declaration" [("name", .text name), ("levels", levels), ("type", x), ("kind", .case (case% "Quotient") [part])]) (by nofun)
  exact ⟨types, _, rfl, since1, h1, part_readied there (named.seen since1.sees) (hx.seen since1.sees) (kinded _)⟩
set_option hygiene false in
macro "declaring " names:term:max named:term:max hx:term:max kinded:term:max " as " x:ident : tactic => `(tactic| (
  onward part_goes (names := $names) (state := State.mk _ _ _ _) (by exact h) (by exact ⟨_, rfl, $named⟩) (by exact $hx) (fun _ => $kinded)
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, $x⟩
  advance))
set_option hygiene false in
macro "levels_now" : tactic => `(tactic| (straight []; refine (levels_read _ _).mpr ?_; straight []))
theorem quotient_parts_told (depth : Nat) {own : Nat → Bool} {equality : Int} {others : List Level} {quotient maker lifter inducter : Int} {environment x : Value} {list : Nat} {state : State} (ready : Ready world own environment state.globals state.objects)
    (hx : Held (hide own state.objects) (.constant equality others) x) (one_level : ∀ declared, world.declared equality = some declared → 1 = declared.levels.length)
    (ids_there : (hide own state.objects)[list]? = some (.list [.int quotient, .int maker, .int lifter, .int inducter])) (fresh_quotient : world.declared quotient = none) (fresh_maker : world.declared maker = none) (kept : LevelsKept (hide own state.objects) state.globals) :
    Calls exported (key% "quotient_parts (Environment, Term, list<int>) -> list<Declaration>") [environment, x, .object list] state
      (Right fun value after => ∃ objects', after = { state with objects := objects' } ∧ Sees state.objects objects' ∧ ∃ items, Items (hide own objects') items value ∧ Paired (Readied (hide own objects')) (Quotients.entries equality quotient maker) items) := by
  obtain ⟨levels, levels_is, levels_there⟩ := kept
  obtain ⟨prop, prop_is, prop_held⟩ := ready.constants.prop
  obtain ⟨locals, globals, objects, output⟩ := state
  dsimp only at *
  have levels_read {objects' : List Object} (locals : List (String × Value)) (post : Post) : Calls exported (key% "QUOTIENT_LEVELS () -> list<text>") [] (State.mk locals globals objects' output) post ↔ post (.value (.object levels)) (State.mk locals globals objects' output) := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [levels_is]
  have prop_read := fun locals objects post => prop_kept (state := State.mk locals globals objects output) (by exact prop_is) locals objects post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  levels_now
  onward text_list_item 1 (State.mk _ _ _ _) (by exact hide_sees levels_there (by nofun))
  rintro _ _ ⟨rfl, -, at_⟩
  obtain rfl := Option.some.inj (at_ (by omega)).symm
  levels_now
  onward text_list_item 2 (State.mk _ _ _ _) (by exact hide_sees levels_there (by nofun))
  rintro _ _ ⟨rfl, -, at_⟩
  obtain rfl := Option.some.inj (at_ (by omega)).symm
  levels_now
  onward checker_comes (own := own) (names := ["u", "v"]) (state := State.mk _ _ _ _) (by exact ready) (by exact ⟨_, rfl, levels_there⟩)
  rintro _ _ ⟨s, more, rfl, -, -, shares, rfl, stands, sees, outside⟩
  have h : Beside world [] s [] (objects ++ more) := .nothing (Stands.with_fewer (places := s.beside) stands (by simp) (by simp))
  have to_ : Sees (hide own objects) ((s.by []).seen (objects ++ more)) := Sees.then sees (Site.with_sees (places := s.beside) (fewer := []) (by simp))
  replace hx := hx.seen to_
  replace ids_there := to_ ids_there (by nofun)
  replace levels_there := to_ levels_there (by nofun)
  replace prop_held := prop_held.seen to_
  have since : Since world [] (s.by []) (objects ++ more) [] (objects ++ more) := .here h.stands
  have ends (types' : List Term) (objects' : List Object) (now : Beside world types' s [] objects') (kept : Sees ((s.by []).seen (objects ++ more)) ((s.by []).seen objects')) : Sees objects objects' ∧ Sees ((s.by []).seen objects') (hide own objects') :=
    ⟨now.outlasts outside (Sees.then to_ kept), shown_beside ready.old outside⟩
  clear outside to_ ready
  have apart : KeysApart [] [] := ⟨List.nodup_nil, by simp⟩
  clear at_
  straight []
  have fits_quotient {types : List Term} {t r : Int} {x y : Term} (kt : typedBy types t = some x) (kr : typedBy types r = some y) : Fit world types 0 (Quotients.quotiented quotient (.free t) (.free r)) :=
    Fit.applied (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨⟨_, kt⟩, ⟨_, kr⟩⟩) (fun declared is => by rw [fresh_quotient] at is; cases is)
  have fits_respecting {types : List Term} {t r into f : Int} {x y z w : Term} (kt : typedBy types t = some x) (kr : typedBy types r = some y) (ki : typedBy types into = some z) (kf : typedBy types f = some w) : Fit world types 0 (Quotients.respecting equality t r into f) :=
    ⟨⟨_, kt⟩, ⟨_, kt⟩, Fit.applied (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨(by show _ < _; omega), (by show _ < _; omega)⟩) (Fit.typed kr),
      Fit.applied (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨⟨_, ki⟩, ⟨⟨_, kf⟩, (by show _ < _; omega)⟩, ⟨_, kf⟩, (by show _ < _; omega)⟩) one_level⟩
  have fits_shown {types : List Term} {t r motive : Int} {x y z : Term} (kt : typedBy types t = some x) (kr : typedBy types r = some y) (km : typedBy types motive = some z) : Fit world types 0 (Quotients.shown maker t r motive) :=
    ⟨⟨_, kt⟩, ⟨_, km⟩, Fit.applied (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨⟨_, kt⟩, ⟨_, kr⟩, (by show _ < _; omega)⟩) (fun declared is => by rw [fresh_maker] at is; cases is)⟩
  have quotient_text : Gives exported (key% "QUOTIENT () -> text") [] (.text "quotient") := by word_does []
  have maker_text : Gives exported (key% "QUOTIENT_OF () -> text") [] (.text "quotient.of") := by word_does []
  have lift_text : Gives exported (key% "QUOTIENT_LIFT () -> text") [] (.text "quotient.lift") := by word_does []
  have induct_text : Gives exported (key% "QUOTIENT_INDUCT () -> text") [] (.text "quotient.induct") := by word_does []
  making (universe_made (.parameter "u") _) as y1 hy1
  straight []
  entering "T" hy1 (by trivial) as xt t kt bt
  straight []
  reading bt as rt ht
  straight [rt.1]
  entering "a" ht (Fit.typed kt) as xa0 a0 ka0 ba0
  clear rt ht; reading bt as rt ht
  straight [rt.1]
  entering "b" ht (Fit.typed kt) as xb0 b0 kb0 bb0
  clear rt ht
  straight []
  refine (prop_read _ _ _).mpr ?_
  straight []
  listing (.next ba0 (.next bb0 .none)) as inner
  over prop_held inner as y2 hy2
  rw [Quotients.relation_over (by have : [t, a0].Nodup := apart% [2, 1]; simpa using this)] at hy2
  straight []
  entering "r" hy2 (by exact ⟨⟨_, kt⟩, ⟨_, kt⟩, trivial⟩) as xr r kr br
  clear inner hy1 hy2 ba0 bb0 ka0 kb0
  straight []
  listing (.next bt (.next br .none)) as shared
  given_id 1
  straight [↓quotient_text.calls]
  one_level Quotients.u as us
  making (constant_made (levels := [Quotients.u]) quotient "quotient" _ ⟨_, rfl, sees us (by nofun)⟩) as y3 hy3
  straight []
  onward variables_goes (state := State.mk _ _ _ _) (by exact h) (by exact shared)
  rintro y4 _ ⟨types1, objects1, rfl, since1, h1, hy4, -⟩
  advance
  straight []
  making (apply_all_is _ (hy3.seen sees) (hy4.seen sees)) as xquot hquot
  replace hquot : Held _ (Quotients.quotiented quotient (.free t) (.free r)) xquot := hquot
  clear hy3 hy4 us
  reading bt as rt ht
  straight [rt.1]
  entering "a" ht (Fit.typed kt) as xa a ka ba
  clear rt ht; reading bt as rt ht
  straight [rt.1]
  entering "b" ht (Fit.typed kt) as xb b kb bb
  clear rt ht
  straight []
  entering "q" hquot (fits_quotient kt kr) as xq q kq bq
  straight []
  making (universe_made (.parameter "v") _) as y5 hy5
  straight []
  entering "B" hy5 (by trivial) as xi into ki bi
  clear hy5
  reading bi as ri hi
  straight [ri.2]
  listing (.next ba .none) as only_a
  over hi only_a as y6 hy6
  rw [Quotients.function_over (r := r) (b := b) (by exact apart% [7, 4, 3, 2, 0])] at hy6
  clear ri hi
  straight []
  entering "f" hy6 (by exact ⟨⟨_, kt⟩, ⟨_, ki⟩⟩) as xf f kf bf
  clear hy6
  reading br as rr hr
  reading ba as ra ha
  reading bb as rb hb
  straight [rr.1, ra.1, rb.1]
  listing_terms (.next ha (.next hb .none)) as pair
  making (apply_all_is _ (hr.seen sees) (pair.seen sees)) as y7 hy7
  clear rr ra rb hr ha hb pair
  straight []
  entering "joined" hy7 (Fit.applied (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨⟨_, ka⟩, ⟨_, kb⟩⟩) (Fit.typed kr)) as xj joined kj bj
  clear hy7
  reading bi as ri hi
  reading bf as rf hf
  reading ba as ra ha
  straight [ri.1, rf.1, ra.1]
  making (apply_made _ (hf.seen sees) (ha.seen sees)) as y8 hy8
  clear ri rf ra hf ha
  reading bf as rf hf
  reading bb as rb hb
  straight [rf.1, rb.1]
  making (apply_made _ (hf.seen sees) (hb.seen sees)) as y9 hy9
  clear rf rb hf hb
  straight []
  listing_terms (.next hi (.next hy8 (.next hy9 .none))) as results
  clear hi hy8 hy9
  straight []
  listing (.next ba (.next bb (.next bj .none))) as three
  one_level Quotients.v as vs
  making (at_levels_told (levels := [Quotients.v]) (hx.seen sees) ⟨_, rfl, sees vs (by nofun)⟩) as y10 hy10
  straight []
  making (apply_all_is _ (hy10.seen sees) (results.seen sees)) as y11 hy11
  straight []
  over hy11 three as y12 hy12
  rw [Quotients.respecting_over (by exact apart% [9, 6, 5, 4, 2, 1, 0])] at hy12
  clear hy10 hy11 vs three results
  straight []
  entering "respects" hy12 (fits_respecting kt kr ki kf) as xs respects ks bs
  clear hy12
  straight []
  listing (.next bq .none) as only_q
  refine (prop_read _ _ _).mpr ?_
  straight []
  over prop_held only_q as y13 hy13
  rw [Quotients.motive_over] at hy13
  straight []
  entering "motive" hy13 (by exact ⟨fits_quotient kt kr, trivial⟩) as xm motive km bm
  clear hy13 only_q
  straight []
  given_id 2
  straight [↓maker_text.calls]
  one_level Quotients.u as us
  making (constant_made (levels := [Quotients.u]) maker "quotient.of" _ ⟨_, rfl, sees us (by nofun)⟩) as y14 hy14
  straight []
  onward variables_goes (state := State.mk _ _ _ _) (by exact h) (by exact shared)
  rintro y15 _ ⟨types1, objects1, rfl, since1, h1, hy15, -⟩
  advance
  reading ba as ra ha
  straight [ra.1]
  listing_terms (.next ha .none) as one_a
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h) (by exact hy15) (by exact one_a)
  rintro y16 _ ⟨types1, objects1, rfl, since1, h1, hy16⟩
  advance
  straight []
  making (apply_all_is _ (hy14.seen sees) (hy16.seen sees)) as xmade hmade
  replace hmade : Held _ ((Term.constant maker [Quotients.u]).applied [.free t, .free r, .free a]) xmade := hmade
  clear hy14 hy15 hy16 one_a us ra ha
  reading bm as rm hm
  straight [rm.1, rm.2]
  listing (.next ba .none) as only_a
  making (apply_made _ (hm.seen sees) (hmade.seen sees)) as y17 hy17
  straight []
  over hy17 only_a as y18 hy18
  rw [Quotients.shown_over (by exact apart% [11, 8, 7, 0])] at hy18
  clear rm hm hy17 hmade only_a
  straight []
  entering "h" hy18 (fits_shown kt kr km) as xh h' kh bh
  clear hy18
  straight []
  listing (.next bm (.next bh (.next bq .none))) as three
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h) (by exact shared) (by exact three)
  rintro y19 _ ⟨types1, objects1, rfl, since1, h1, five⟩
  advance
  reading bm as rm hm
  reading bq as rq hq
  straight [rm.1, rq.1]
  making (apply_made _ (hm.seen sees) (hq.seen sees)) as y20 hy20
  straight []
  over hy20 five as xinduct hinduct
  rw [show Term.over false (_ ++ _) _ = Quotients.induct quotient maker from Quotients.induct_over (by exact apart% [12, 9, 6, 1, 0])] at hinduct
  clear rm rq hm hq hy20 five three
  straight [↓quotient_text.calls]
  level_name
  straight []
  making (universe_made (.parameter "u") _) as y21 hy21
  straight []
  over hy21 shared as y22 hy22
  replace hy22 := Eq.subst (motive := fun term => Held _ term _) (Quotients.former_over) hy22
  clear hy21
  straight []
  declaring ["u"] name hy22 (.quotient _ (by decide) (by decide)) as former_made
  clear name hy22
  straight [↓maker_text.calls]
  level_name
  straight []
  listing (.next ba .none) as only_a
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h) (by exact shared) (by exact only_a)
  rintro y23 _ ⟨types1, objects1, rfl, since1, h1, three⟩
  advance
  straight []
  over hquot three as y24 hy24
  replace hy24 := Eq.subst (motive := fun term => Held _ term _) (Quotients.of_over (by exact apart% [12, 9, 8])) hy24
  clear only_a three
  straight []
  declaring ["u"] name hy24 (.quotient _ (by decide) (by decide)) as of_made
  clear name hy24
  straight [↓lift_text.calls]
  refine (levels_read _ _).mpr ?_
  straight []
  listing (.next bi (.next bf (.next bs (.next bq .none)))) as four
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h) (by exact shared) (by exact four)
  rintro y25 _ ⟨types1, objects1, rfl, since1, h1, six⟩
  advance
  reading bi as ri hi
  straight [ri.1]
  over hi six as y26 hy26
  replace hy26 := Eq.subst (motive := fun term => Held _ term _) (Quotients.lift_over (by exact apart% [12, 9, 6, 5, 4, 2])) hy26
  clear ri hi four six
  straight []
  declaring ["u", "v"] levels_there hy26 .lift as lift_made
  clear hy26
  straight [↓induct_text.calls]
  level_name
  straight []
  declaring ["u"] name hinduct .induct as induct_made
  straight []
  obtain ⟨since1, h1, parts⟩ := h.lists (holds := Readied) (fun sees is => is.seen sees) (.next former_made (.next of_made (.next lift_made (.next induct_made .none))))
  obtain ⟨raw, shows⟩ := ends _ _ h1 (Sees.then since.sees since1.sees)
  obtain ⟨at_, items, same, there, long, each⟩ := parts
  have listed := shows there (by nofun)
  have readied : Paired (Readied (hide own _)) _ items := ⟨long, fun place one is => let ⟨item, i, r⟩ := each place one is; ⟨item, i, r.seen shows⟩⟩
  exact ⟨by exact raw, items, ⟨at_, same, by exact listed⟩, by exact readied⟩
rests_on quotient_parts_told
end Language.Kernel
