/- The kernel's comparison of two terms, `same`. -/
import compared
import one_term
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
theorem same_there : exported.function (key% "same (Term, Term) -> bool") = some (function% "same (Term, Term) -> bool") := by known
theorem same_shape_there : exported.function (key% "same_shape (Shape, Shape) -> bool") = some (function% "same_shape (Shape, Shape) -> bool") := by known

/-- Two objects of the program are one where they stand at one place. -/
theorem same_object_is (a b : Nat) : Gives exported (key% "same_object (Term, Term) -> bool") [.object a, .object b] (.truth (a = b)) := by word_does [of_word]
/-- `same` says yes only of one term, where the comparison of the shapes does. -/
theorem same_of_shapes {one other : Term} {x y : Value} (state : State) (hx : Held state.objects one x) (hy : Held state.objects other y)
    (shapes : ∀ (s t : Value) (state' : State), state'.objects = state.objects → Shaped state.objects one s → Shaped state.objects other t → Calls exported (key% "same_shape (Shape, Shape) -> bool") [s, t] state' (New state' (Says (one = other) True))) :
    Calls exported (key% "same (Term, Term) -> bool") [x, y] state (New state (Says (one = other) True)) := by
  obtain ⟨s, _, hs, sx⟩ := hx.compared
  obtain ⟨t, _, ht, sy⟩ := hy.compared
  refine .of_does same_there rfl ?_
  obtain ⟨a, _, _, rfl, _⟩ := Held.is.mp hx
  obtain ⟨b, _, _, rfl, _⟩ := Held.is.mp hy
  body_does [sx, sy, ↓(same_ints _ _).calls, ↓(same_object_is _ _).calls]
  refine ⟨fun _ => ⟨fun one_object => New.same ⟨_, rfl, fun _ => hx.once (one_object ▸ hy), by simp⟩, fun _ => Calls.new (state := State.mk _ _ _ _) (shapes s t _ rfl hs ht) ?_⟩, fun _ => New.same ⟨false, rfl, by simp, by simp⟩⟩
  intro value more is
  body_does
  exact ⟨_, _, rfl, rfl, is⟩

/-- A no after some objects more. -/
theorem no_more {now : State} {yes : Prop} (more : List Object) :
    New now (Says yes True) (.value (.truth false)) { now with objects := now.objects ++ more } := ⟨_, more, rfl, rfl, false, rfl, by simp, by simp⟩

/-- An answer after two parts were compared. -/
theorem both {now : State} {holds : List Object → Value → Prop} {value : Value} {more others : List Object} (is : holds (now.objects ++ (more ++ others)) value) :
    New now holds (.value value) { now with objects := now.objects ++ more ++ others } := ⟨_, more ++ others, rfl, by simp only [List.append_assoc], by simpa only [List.append_assoc] using is⟩

/-- Two shapes of two kinds are told apart. -/
macro "other_kind" ht:ident : tactic => `(tactic| (
  simp only [Shaped] at $ht:ident
  first
    | subst $ht
    | (obtain ⟨_, _, shape, _⟩ := $ht; subst shape)
    | (obtain ⟨_, _, _, shape, _⟩ := $ht; subst shape)
    | (obtain ⟨_, _, _, _, shape, _⟩ := $ht; subst shape)
  body_does
  exact ⟨_, [], rfl, by simp, false, rfl, by simp, by simp⟩))
/-- Two parts compared, the first by what is known of it. -/
macro "compares " call:term " with " truth:ident is:ident : tactic => `(tactic| (
  refine Calls.new (state := State.mk _ _ _ _) $call ?_
  rintro _ _ ⟨$truth, answer, $is, _⟩
  subst answer
  body_does))
/-- The answer is that of the parts. -/
macro "answers" : tactic => `(tactic| exact ⟨_, _, rfl, by first | rfl | (simp only [List.append_assoc]; rfl), _, rfl, by simp_all, by simp⟩)
macro "shapes_of" hx:ident hy:ident : tactic => `(tactic| refine same_of_shapes _ $hx $hy fun s t now same hs ht => .of_does same_shape_there rfl ?_)
set_option maxHeartbeats 4000000 in
/-- The kernel's comparison of two terms never fails, and its yes means that they are one term, names of binders apart. -/
theorem same_is (one : Term) : ∀ (other : Term) (x y : Value) (state : State), Held state.objects one x → Held state.objects other y →
    Calls exported (key% "same (Term, Term) -> bool") [x, y] state (New state (Says (one = other) True)) := by
  induction one with
  | bound index =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    simp only [Shaped] at hs; subst hs
    cases other with
    | bound index' => simp only [Shaped] at ht; subst ht; body_does [↓(same_ints _ _).calls]; exact New.same ⟨_, rfl, by simp; omega, by simp⟩
    | _ => other_kind ht
  | free id =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    simp only [Shaped] at hs; subst hs
    cases other with
    | free id' => simp only [Shaped] at ht; subst ht; body_does [↓(same_ints _ _).calls]; exact New.same ⟨_, rfl, by simp, by simp⟩
    | _ => other_kind ht
  | numeral value =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    simp only [Shaped] at hs; subst hs
    cases other with
    | numeral value' => simp only [Shaped] at ht; subst ht; body_does [↓(same_ints _ _).calls]; exact New.same ⟨_, rfl, by simp, by simp⟩
    | _ => other_kind ht
  | quoted value =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    simp only [Shaped] at hs; subst hs
    cases other with
    | quoted value' => simp only [Shaped] at ht; subst ht; body_does [↓(same_texts _ _).calls]; exact New.same ⟨_, rfl, by simp, by simp⟩
    | _ => other_kind ht
  | sort level =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    simp only [Shaped] at hs; subst hs
    cases other with
    | sort level' => simp only [Shaped] at ht; subst ht; body_does [↓(level_same_is _ _).calls]; exact New.same ⟨_, rfl, by simp, by simp⟩
    | _ => other_kind ht
  | constant id levels =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, rfl, ha⟩ := hs
    cases other with
    | constant id' levels' =>
      obtain ⟨_, _, rfl, hb⟩ := ht
      rw [← same] at ha hb
      body_does [↓(same_ints _ _).calls]
      refine ⟨fun ids => ?_, fun ids => New.same ⟨false, rfl, by simp, by simp⟩⟩
      compares pairwise_levels _ ha hb with truth is
      exact ⟨_, _, rfl, rfl, truth, rfl, fun yes => ⟨ids, is yes⟩, by simp⟩
    | _ => other_kind ht
  | large limbs =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, rfl, ha, hp⟩ := hs
    cases other with
    | large limbs' =>
      obtain ⟨_, _, rfl, hb, hq⟩ := ht
      rw [← same] at ha hb hp hq
      body_does
      refine Calls.new (state := State.mk _ _ _ _) (compared_is _ ha hb hp hq) ?_
      rintro _ _ ⟨order, rfl, is⟩
      body_does [↓(same_ints _ _).calls]
      exact ⟨_, _, rfl, rfl, _, rfl, by simpa using is, by simp⟩
    | _ => other_kind ht
  | apply function argument ih jh =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, rfl, ha, hp⟩ := hs
    cases other with
    | apply function' argument' =>
      obtain ⟨_, _, rfl, hb, hq⟩ := ht
      rw [← same] at ha hb hp hq
      body_does
      compares ih function' _ _ _ ha hb with first first_is
      refine ⟨fun yes => ?_, fun no => no_more _⟩
      compares jh argument' _ _ _ (hp.later _) (hq.later _) with second second_is
      exact both ⟨second, rfl, fun also => ⟨first_is yes, second_is also⟩, by simp⟩
    | _ => other_kind ht
  | lambda domain body ih jh =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, _, rfl, ha, hp⟩ := hs
    cases other with
    | lambda domain' body' =>
      obtain ⟨_, _, _, rfl, hb, hq⟩ := ht
      rw [← same] at ha hb hp hq
      body_does
      compares ih domain' _ _ _ ha hb with first first_is
      refine ⟨fun yes => ?_, fun no => no_more _⟩
      compares jh body' _ _ _ (hp.later _) (hq.later _) with second second_is
      exact both ⟨second, rfl, fun also => ⟨first_is yes, second_is also⟩, by simp⟩
    | _ => other_kind ht
  | pi domain body ih jh =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, _, rfl, ha, hp⟩ := hs
    cases other with
    | pi domain' body' =>
      obtain ⟨_, _, _, rfl, hb, hq⟩ := ht
      rw [← same] at ha hb hp hq
      body_does
      compares ih domain' _ _ _ ha hb with first first_is
      refine ⟨fun yes => ?_, fun no => no_more _⟩
      compares jh body' _ _ _ (hp.later _) (hq.later _) with second second_is
      exact both ⟨second, rfl, fun also => ⟨first_is yes, second_is also⟩, by simp⟩
    | _ => other_kind ht
  | letIn type value body ih jh kh =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, _, _, rfl, ha, hp, hv⟩ := hs
    cases other with
    | letIn type' value' body' =>
      obtain ⟨_, _, _, _, rfl, hb, hq, hw⟩ := ht
      rw [← same] at ha hb hp hq hv hw
      body_does
      compares ih type' _ _ _ ha hb with first first_is
      refine ⟨fun yes => ?_, fun no => ?_⟩
      · compares jh value' _ _ _ (hp.later _) (hq.later _) with second second_is
        refine ⟨fun also => ?_, fun no => both ⟨false, rfl, by simp, by simp⟩⟩
        compares kh body' _ _ _ ((hv.later _).later _) ((hw.later _).later _) with third third_is
        rw [List.append_assoc]
        exact both ⟨third, rfl, fun last => ⟨first_is yes, second_is also, third_is last⟩, by simp⟩
      · exact no_more _
    | _ => other_kind ht
  | projection owner field of ih =>
    intro other x y state hx hy
    refine same_of_shapes state hx hy fun s t now same hs ht => .of_does same_shape_there rfl ?_
    obtain ⟨_, _, rfl, ha, hp⟩ := hs
    cases other with
    | projection owner' field' of' =>
      obtain ⟨_, _, rfl, hb, hq⟩ := ht
      rw [← same] at ha hb hp hq
      body_does [↓(same_ints _ _).calls, ↓is_constant_is ha hb]
      have differs : New now (Says (owner = owner' ∧ field = field' ∧ of = of') True) (.value (.truth false)) now :=
        New.same ⟨false, rfl, by simp, by simp⟩
      refine ⟨fun _ owners => ⟨fun fields => ?_, fun _ => differs⟩, fun _ => differs⟩
      compares ih of' _ _ _ hp hq with last last_is
      exact ⟨_, _, rfl, rfl, last, rfl, fun yes => ⟨owners, fields, last_is yes⟩, by simp⟩
    | _ => other_kind ht
rests_on same_is
end Language.Kernel
