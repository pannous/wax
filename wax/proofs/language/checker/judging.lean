/- The judgement of a term: the one the checker made earlier, or what the rules conclude of the term's parts. -/
import concluding
import definitional
import stating
import spelling
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

optional_words checked "Checked"

theorem There.here {α : Type} {found : Option α} {value : α} {next : α → Prop} (is : found = some value) (so : next value) : There found next := by rw [is]; exact so
/-- An object made while a check went on is seen. -/
theorem Stands.anew {objects more : List Object} {address : Nat} {object : Object} (h : Stands world types s objects) (past : objects.length ≤ address) (there : (objects ++ more)[address]? = some object) : (s.seen (objects ++ more))[address]? = some object := by
  have out : s.own address = false := by
    cases is : s.own address
    · rfl
    · have := h.checking.inside _ (s.own_is.mp is); omega
  simp [Site.seen, hide, List.getElem?_mapIdx, there, out]
/-- An item read twice is one item. -/
theorem checked_list_same {address : Nat} {items : List Value} (at_ : Int) (state : State) (there : state.objects[address]? = some (.list items)) :
    Calls exported (key% "# (list<Checked>, int) -> Checked") [.object address, .int at_] state (Right fun value after => after = state ∧ value ∈ items ∧ items[(if at_ < 0 then at_ + items.length else at_ - 1).toNat]? = some value) := by
  have counts := fun locals post => checked_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
  refine ⟨fun low => item_right fun value inside is => ⟨rfl, List.mem_of_getElem? is, by rwa [if_pos low]⟩, fun high => item_right fun value inside is => ⟨rfl, List.mem_of_getElem? is, by rw [if_neg (by omega)]; rw [show (at_ - 1).toNat = at_.toNat - 1 by omega]; exact is⟩⟩

macro "earlier% " name:str : term => `(variable% $name ∈ "earlier_judgement (Checker, Term) -> Checked?")
theorem earlier_judgement_comes (depth : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls (checking depth) (key% "earlier_judgement (Checker, Term) -> Checked?") [.object s.checker, x] state (Comes world types s state (Perhaps (Judgement world s.names term))) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨keys, values, mapped, all⟩ := h.checking.indexed
  obtain ⟨hash, parts⟩ := (hx.seen hide_sees).parts
  have hash_is := fun locals => (parts (State.mk locals state.globals state.objects state.world) rfl).1
  refine Calls.right (function := function% "earlier_judgement (Checker, Term) -> Checked?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fields, Site.fields, hash_is, List.lookup]
  onward places_get depth _ _ (by exact mapped)
  rintro found _ ⟨rfl, found_is⟩
  straight []
  have found_as : found = .nothing ∨ ∃ list ints, found = .object list ∧ (s.seen state.objects)[list]? = some (.list (List.map Value.int ints)) := by
    rcases found_is with is | ⟨_, -, is⟩
    · exact .inl is
    · exact .inr (let ⟨list, ints, is, there⟩ := all _ (List.mem_of_getElem? is); ⟨list, ints, is, there⟩)
  rcases found_as with rfl | ⟨list, ints, rfl, there⟩
  case' inl =>
    straight [↓listed_ints_absent.calls, ↓(walks _).calls]
    have since := h.beside [Object.list []]
    obtain ⟨list, list_is, there⟩ : ∃ list, state.objects.length = list ∧ (s.seen (state.objects ++ [Object.list []]))[list]? = some (.list (List.map Value.int [])) := ⟨_, rfl, h.fresh _⟩
    simp only [list_is]
  case' inr =>
    straight [↓(listed_ints_there _).calls, ↓(walks _).calls]
    have since := Since.here h
  all_goals
    refine (int_list_count _ (by exact hide_sees there (by nofun)) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun _ now => ∃ types' objects', Since world _ s _ types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (variable% "held·" 0 ∈ "earlier_judgement (Checker, Term) -> Checked?") = some (.object list) ∧ now.read (earlier% "c") = some (.object s.checker) ∧ now.read (earlier% "t") = some x) _ rfl ?_
      ⟨_, _, .here since.stands, rfl, rfl, rfl, by reads, by reads, by reads⟩ ?_⟩
    · rintro done ⟨locals, _, _, _⟩ within ⟨types2, objects2, since2, rfl, rfl, rfl, held_is, c_is, t_is⟩
      turning [held_is, c_is, t_is]
      onward int_list_item _ _ (by exact hide_sees (since2.sees there (by nofun)) (by nofun))
      rintro item _ ⟨rfl, among, -⟩
      obtain ⟨number, -, rfl⟩ := List.mem_map.mp among
      obtain ⟨steps2, budget2, depth2, fields2⟩ := since2.stands.reads
      obtain ⟨items, items_there, each⟩ := since2.stands.checking.judging
      turning [held_is, c_is, t_is, fields2, Site.fields, List.lookup]
      onward checked_list_same _ _ (by exact items_there)
      rintro item _ ⟨rfl, among, item_at⟩
      obtain ⟨other, type, ⟨⟨address, y, z, rfl, judged_there, hy, hz⟩, typed, fits, fits', owns⟩⟩ := each _ among
      have inside := fun address own => since2.stands.checking.inside address (s.own_is.mp own)
      turning [held_is, c_is, t_is, part_is (hide_sees judged_there (by nofun)), List.lookup]
      onward same_apart (State.mk _ _ _ _) (by exact hy) (by exact hx.seen (since.then since2).sees) inside
      rintro _ _ ⟨yes, more, rfl, rfl, means⟩
      have since3 := since2.stands.beside more
      have onto := since2.then since3
      obtain ⟨steps3, budget3, depth3, fields3⟩ := since3.stands.reads
      turning [held_is, c_is, t_is, fields3, Site.fields, List.lookup, read_beside]
      refine ⟨fun is => ?_, fun _ => ⟨⟨_, _, onto, rfl, by carried held_is, by carried c_is, by carried t_is⟩, by simp [State.read, State.write, lookup_replaced, limitOf]⟩⟩
      refine There.here (by carried c_is) ?_
      turning [fields3, Site.fields, List.lookup]
      refine There.here (value := .int number) (by simp [State.read, State.write, lookup_replaced]) ?_
      onward checked_list_same _ (State.mk _ _ _ _) (by exact kept more items_there)
      rintro item _ ⟨rfl, -, item_at'⟩
      cases item_at.symm.trans item_at'
      cases means is
      exact ⟨types2, _, rfl, since.then onto, .inr ⟨⟨address, rfl⟩, type, ⟨address, y, z, rfl, since3.sees judged_there (by nofun), hy.seen since3.sees, hz.seen since3.sees⟩, typed, fits, fits', owns⟩⟩
    · rintro ⟨locals, _, _, _⟩ ⟨types2, objects2, since2, rfl, rfl, rfl, held_is, c_is, t_is⟩
      turning []
      exact ⟨types2, since.then since2, .inl rfl⟩
rests_on earlier_judgement_comes

/-- The number of a judgement kept under its term's hash. -/
theorem judged_kept (depth : Nat) {list : Nat} {ints : List Int} (hash : Int) (state : State) (h : Stands world types s state.objects) (there : (s.seen state.objects)[list]? = some (.list (ints.map .int))) :
    Calls (checking depth) (key% "set (list<int>, map<int, list<int>>, int) -> ø") [.object list, .object s.judgedMap, .int hash] state (Comes world types s state fun _ _ _ => True) := by
  obtain ⟨keys, values, mapped, all⟩ := h.checking.indexed
  refine (places_set depth (.object list) hash state mapped).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨else_, keys', values', mapped', entered⟩ := given
  have own : ∀ address ∈ among s.judged, address ∈ s.owned := fun _ => s.judged_owned
  have sees : Sees (s.seen state.objects) (s.seen after.objects) := else_.grown.sees fun address at_ => s.own_is.mpr (own _ at_)
  have indexed : Indexed s after.objects := by
    refine ⟨keys', values', mapped', fun value is => ?_⟩
    rcases entered.each mapped'.2.2.2.2.2.2.2 is with is | rfl
    · obtain ⟨address, ints, at_, there⟩ := all _ is; exact ⟨address, ints, at_, sees there (by nofun)⟩
    · exact ⟨_, ints, rfl, sees there (by nofun)⟩
  have apart := h.checking.apart
  simp only [Site.owned, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at apart
  refine ⟨types, after.objects, by have := else_.locals; have := else_.globals; have := else_.world; cases after; simp_all, .of (more := []) h else_.grown own (by simp) ?_, trivial⟩
  have := h.checking.but [] (h.checking.still rfl else_.grown own) (.inl (by grind)) (.inl ⟨by grind, rfl⟩) (.inl (by grind)) (.inl (by grind)) (.inl (by grind)) (.inr indexed) (.inl (by grind))
  simpa using this
rests_on judged_kept

/-- What the rules come to, `depth` calls deep, for a term whose variables have types. -/
def Walks (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → term.Known types →
  Calls (checking depth) (key% "rules_walked (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world s.names term))
def JudgesTerms (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → term.Known types →
  Calls (checking depth) (key% "judgement (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world s.names term))
theorem judgement_comes (depth : Nat) (walks : ∀ less, less < depth → Walks world less) : JudgesTerms world depth := by
  intro types s state term x h shares hx known
  have fills (value : Value) : Gives exported (key% "λ (fn λ, Term) -> Term" ∈ "checker (Environment, list<text>) -> Checker") [value] value := by word_does []
  refine Calls.right (function := function% "judgement (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward earlier_judgement_comes depth (state := State.mk _ _ _ _) (by exact h) (by exact hx)
  rintro found _ ⟨types1, objects1, rfl, since1, found_is⟩
  rcases found_is with rfl | ⟨⟨address, rfl⟩, judged⟩
  case' inl =>
    straight [↓checked_absent.calls]
    onward walks depth (by omega) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hx.seen since1.sees) (known.later since1)
    rintro made _ ⟨types2, objects2, rfl, since2, judged⟩
    have since := since1.then since2
    obtain ⟨steps, budget, depth_, fields⟩ := since2.stands.reads
    obtain ⟨keys, values, mapped, all⟩ := since2.stands.checking.indexed
    obtain ⟨hash, parts⟩ := ((hx.seen since.sees).seen hide_sees).parts
    have hash_is := fun locals => (parts (State.mk locals state.globals objects2 state.world) rfl).1
    straight [fields, Site.fields, hash_is, List.lookup]
    onward places_get depth _ _ (by exact mapped)
    rintro found _ ⟨rfl, found_is⟩
    have found_as : found = .nothing ∨ ∃ list ints, found = .object list ∧ (s.seen objects2)[list]? = some (.list (List.map Value.int ints)) := by
      rcases found_is with is | ⟨_, -, is⟩
      · exact .inl is
      · exact .inr (let ⟨list, ints, is, there⟩ := all _ (List.mem_of_getElem? is); ⟨list, ints, is, there⟩)
    straight []
    rcases found_as with rfl | ⟨list, ints, rfl, there⟩
    case' inl =>
      straight [↓listed_ints_absent.calls]
      have since3 := since2.stands.beside [Object.list []]
      obtain ⟨ints, list, list_is, there⟩ : ∃ (ints : List Int) (list : Nat), objects2.length = list ∧ (s.seen (objects2 ++ [Object.list []]))[list]? = some (.list (List.map Value.int ints)) := ⟨[], _, rfl, since2.stands.fresh _⟩
      simp only [list_is]
    case' inr =>
      straight [↓(listed_ints_there _).calls]
      have since3 := Since.here since2.stands
    all_goals
      obtain ⟨steps3, budget3, depth3, fields3⟩ := since3.stands.reads
      obtain ⟨items, items_there, each⟩ := since3.stands.checking.judging
      straight [fields3, Site.fields, List.lookup]
      refine (checked_list_count _ (by exact items_there) _).mpr ?_
      have since4 := since3.stands.beside [Object.list [Value.int items.length]]
      have single := since3.stands.fresh (Object.list [Value.int items.length])
      straight []
      onward int_list_joined (others := [Value.int items.length]) (State.mk _ _ _ _) (by exact hide_sees (since4.sees there (by nofun)) (by nofun)) (by simp)
      rintro value _ ⟨more, joined, rfl, rfl, past, listed⟩
      have since5 := since4.stands.beside more
      have onto := (since3.then since4).then since5
      obtain ⟨hash, parts⟩ := ((hx.seen (since.then onto).sees).seen hide_sees).parts
      obtain ⟨steps5, budget5, depth5, fields5⟩ := since5.stands.reads
      straight [fun locals => (parts (State.mk locals state.globals _ state.world) rfl).1, fields5, Site.fields, List.lookup]
      onward judged_kept (ints := ints ++ [(items.length : Int)]) depth hash (state := State.mk _ _ _ _) (by exact since5.stands) (by exact since4.stands.anew past (by simpa using listed))
      rintro _ _ ⟨types6, objects6, rfl, since6, -⟩
      have since := since.then (onto.then since6)
      have ended := judged.since (onto.then since6)
      straight []
  case' inr =>
    straight [↓(checked_there _).calls]
    have ended := judged
    have since := since1
  all_goals
    obtain ⟨type, one, y, z, is, there, hy, hz, typed, fits, fits'⟩ := Judgement.parts ended
    cases is
    obtain ⟨steps, budget, depth_, fields⟩ := since.stands.reads
    straight [part_is (hide_sees there (by nofun)), fields, Site.fields, List.lookup]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    straight [↓(fills _).calls]
    refine (checked_makes _ _ _ _).mpr ?_
    straight []
    have since7 := since.stands.beside [Object.record "Checked" [("term", y), ("type", z)]]
    exact ⟨_, since.then since7, type, ⟨_, y, z, rfl, since.stands.fresh _, hy.seen since7.sees, hz.seen since7.sees⟩, typed, fits, fits', ended.owns⟩
rests_on judgement_comes
end Language.Kernel
