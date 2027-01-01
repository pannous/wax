/- What the head of a term is eliminated to: a quotient's lift at a made value, an operation on two texts. -/
import eliminating
import unfolding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

theorem Term.applied_append (function : Term) (given more : List Term) : function.applied (given ++ more) = (function.applied given).applied more := List.foldl_append
/-- An argument put for an equal one. -/
theorem Becomes.argument {hypotheses : Hypotheses} {function one other : Term} (before after : List Term) (equal : Becomes world hypotheses one other) :
    Becomes world hypotheses (function.applied (before ++ one :: after)) (function.applied (before ++ other :: after)) := by
  rw [Term.applied_append, Term.applied_append]; exact (Becomes.apply (.here _) equal).applied (given := after)
/-- A list with the item at a place, those before it and those after. -/
theorem cut_at {α : Type} {all : List α} {place : Nat} {one : α} (is : all[place]? = some one) : all = all.take place ++ one :: all.drop (place + 1) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp is
  rw [List.getElem_cons_drop, List.take_append_drop]

/-- An object just made is seen. -/
theorem Stands.fresh {objects : List Object} (h : Stands world types s objects) (object : Object) : (s.seen (objects ++ [object]))[objects.length]? = some object := by
  have out : s.own objects.length = false := by
    cases is : s.own objects.length
    · rfl
    · exact absurd (h.checking.inside _ (s.own_is.mp is)) (Nat.lt_irrefl _)
  simp [Site.seen, hide, out]
theorem Stands.alone {objects : List Object} {term : Term} {value : Value} (h : Stands world types s objects) (is : Held (s.seen objects) term value) : AllHeld (s.seen (objects ++ [.list [value]])) [term] (.object objects.length) :=
  ⟨_, _, rfl, h.fresh _, rfl, fun place other at_ => match place, at_ with
    | 0, at_ => ⟨value, rfl, by cases at_; exact is.seen (h.beside _).sees⟩⟩

/-! ### Quotients -/

syntax "taken_word " ident str : command
set_option hygiene false in  -- the parts of a proof by `rintro` are taken by their bare names
open Lean in
/-- `!` gives the value there is, and nothing where there is none. -/
macro_rules
  | `(taken_word $name $item) => do
    let taken := Syntax.mkStrLit s!"! ({item.getString}?) -> {item.getString}"
    let missing := mkIdentFrom name (name.getId.appendAfter "_missing")
    `(missing_word $name $item
      theorem $(mkIdentFrom name (name.getId.appendAfter "_taken")) (state : State) (is : value = .nothing ∨ ∃ address, value = .object address) :
          Calls exported (key% $taken) [value] state (Right fun found after => after = state ∧ found = value ∧ ∃ address, value = .object address) := by
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        rcases is with rfl | ⟨address, rfl⟩
        · straight [↓($missing (.inl ⟨rfl, rfl⟩)).calls]
          refine (raises _ _).then ?_
          rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial
        · straight [↓($missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls])
taken_word quotients "Quotients"
theorem Term.is.whole {term : Term} {id : Int} (is : term.head.is id) : ∃ levels, term = (Term.constant id levels).applied term.arguments := by
  obtain ⟨levels, is, -⟩ := is
  exact ⟨levels, by rw [← is, term.taken_apart]⟩
theorem quotient_made (depth : Nat) (less : Below world depth) {id : Int} {levels : List Level} {given : List Term} {x part : Value} {state : State} {major : Nat} (high : 4 < major)
    (majors : Gives exported (key% "quotient_major (QuotientPart) -> int") [part] (.int major))
    (rule : ∀ hypotheses maker others carrier relation value function (before : List Term), world.made = some maker → before.length + 1 = major → before[3]? = some function →
      Becomes world hypotheses ((Term.constant id levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])) (.apply function value))
    (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hg : AllHeld (s.seen state.objects) given x) (fits : ∀ value ∈ given, Fit world types 0 value) :
    Calls (checking depth) (key% "quotient_step (Checker, QuotientPart, list<Term>) -> Term?") [.object s.checker, part, x] state (Comes world types s state (Perhaps (Result world ((Term.constant id levels).applied given)))) := by
  have function_at : Gives exported (key% "QUOTIENT_FUNCTION () -> int") [] (.int 4) := by word_does []
  have in_place (x : Value) : Gives exported (key% "in_place (Quotients) -> Quotients") [x] x := by word_does []
  refine Calls.right (function := function% "quotient_step (Checker, QuotientPart, list<Term>) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  have counts := fun locals post => hg.counts (State.mk locals state.globals state.objects state.world) hide_sees post
  straight [↓majors.calls, ↓(same_ints _ _).calls, ↓counts, ↓(Language.Kernel.below _ _).calls]
  refine ⟨fun zero => by omega, fun _ => ⟨fun few => ⟨types, .here h, .inl rfl⟩, fun enough => ?_⟩⟩
  onward hg.item major (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro m _ ⟨rfl, value, at_, hm⟩
  rw [show ((major : Int) - 1).toNat = major - 1 by omega] at at_
  straight []
  onward (less depth (by omega)).computed (by exact h) shares hm (fits _ (List.mem_of_getElem? at_))
  rintro y _ ⟨types1, objects1, rfl, since1, made, hy, computes⟩
  obtain ⟨steps, budget, depth_, fields⟩ := since1.stands.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, -, -, quotients_is, -, -, speaks, -⟩, -⟩ := since1.stands.tells
  have part := part_is (environment _ since1.stands.shows)
  rcases speaks with ⟨rfl, -⟩ | ⟨record, former, maker, maker_id, rfl, there, named, known⟩
  · straight [fields, Site.fields, List.lookup, environment_is, part, quotients_is]
    onward quotients_taken _ (.inl rfl)
    rintro _ _ ⟨-, -, _, bad⟩; cases bad
  have part' := part_is (hide_sees there (by nofun))
  straight [fields, Site.fields, List.lookup, environment_is, part, quotients_is]
  onward quotients_taken _ (.inr ⟨record, rfl⟩)
  rintro _ _ ⟨rfl, rfl, -⟩
  straight [↓(in_place _).calls, part']
  onward made_by_comes (by exact since1.stands) hy named
  rintro _ _ ⟨types2, objects2, rfl, since2, rfl⟩
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨types2, since1.then since2, .inl rfl⟩, fun three is => ?_⟩
  have hg2 := hg.seen (since1.then since2).sees
  straight [↓function_at.calls]
  onward hg2.item 4 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro f _ ⟨rfl, function, function_there, hf⟩
  straight []
  onward arguments_comes (by exact since2.stands) (hy.seen since2.sees)
  rintro items _ ⟨types3, objects3, rfl, since3, all⟩
  straight []
  onward all.item 3 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro v _ ⟨rfl, third, third_there, hv⟩
  straight []
  have since4 := since3.stands.beside [.list [v]]
  have alone := since3.stands.alone hv
  onward dropped_comes (count := major) (by exact since4.stands) (by omega) (hg2.seen (since3.then since4).sees)
  rintro rest _ ⟨types5, objects5, rfl, since5, hrest⟩
  straight []
  onward joined_comes (by exact since5.stands) (alone.seen since5.sees) hrest
  rintro whole _ ⟨types6, objects6, rfl, since6, hwhole⟩
  straight []
  have past := (since3.then since4).then (since5.then since6)
  onward apply_comes (by exact since6.stands) (hf.seen past.sees) hwhole
  rintro w _ ⟨types7, objects7, rfl, since7, hw⟩
  straight []
  have all_since := ((since1.then since2).then past).then since7
  refine ⟨_, all_since, .inr ⟨hw.address, _, hw, ?_⟩⟩
  obtain ⟨others, made_is⟩ := is.whole
  have cut := cut_at at_
  rw [show major - 1 + 1 = major by omega] at cut
  have length : (given.take (major - 1)).length + 1 = major := by simp; omega
  have before3 : (given.take (major - 1))[3]? = some function := by rw [List.getElem?_take, ite_eq_left (by omega)]; exact function_there
  have parts := (made_is ▸ computes.2 : Fit world types1 0 ((Term.constant maker_id others).applied made.arguments)).parts
  obtain ⟨carrier, relation, last, arguments_are⟩ : ∃ a b c, made.arguments = [a, b, c] := by
    match h : made.arguments, three with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have third_is : last = third := by rw [arguments_are] at third_there; exact Option.some.inj third_there
  subst third_is
  have fits1 := since1.all fits
  have all_given := Term.Within.arguments (hypotheses := typedBy types1) (function := .constant id levels) (given := given)
  have made_all := computes.3.then (all_given _ (List.mem_of_getElem? at_))
  have pieces := (Inside.applied.mp (made_is ▸ made_all : ((Term.constant maker_id others).applied made.arguments).Within _ _)).2
  refine Computes.since (types := types1) ⟨?_, ?_, Inside.applied.mpr ⟨all_given _ (List.mem_of_getElem? function_there), fun value at_ => ?_⟩, fun idle => absurd idle.of_applied fun no => no⟩ ((since2.then past).then since7)
  · rw [show (Term.constant id levels).applied given = _ from congrArg _ cut]
    refine .past (fun id at_ => (cut ▸ (Inside.applied.mpr ⟨.bare rfl, fun one among => ?_⟩ : ((Term.constant _ levels).applied (given.take (major - 1) ++ made :: given.drop major)).Within _ _) id at_)) (.argument _ _ computes.1) ?_
    · rcases List.mem_append.mp among with among | among
      · exact all_given _ (List.mem_of_mem_take among)
      · rcases List.mem_cons.mp among with rfl | among
        · exact made_all
        · exact all_given _ (List.mem_of_mem_drop among)
    have := (rule (typedBy types1) maker_id others carrier relation last function _ known length before3).applied (given := given.drop major)
    rw [← arguments_are, ← made_is, ← Term.applied_append, List.append_assoc] at this
    exact this
  · refine Fit.applied (fun value at_ => ?_) (fits1 _ (List.mem_of_getElem? function_there))
    rcases List.mem_append.mp at_ with at_ | at_
    · exact List.mem_singleton.mp at_ ▸ parts.2 last (by simp [arguments_are])
    · exact fits1 _ (List.mem_of_mem_drop at_)
  · rcases List.mem_append.mp at_ with at_ | at_
    · exact List.mem_singleton.mp at_ ▸ pieces last (by simp [arguments_are])
    · exact all_given _ (List.mem_of_mem_drop at_)
rests_on quotient_made
end Language.Kernel
