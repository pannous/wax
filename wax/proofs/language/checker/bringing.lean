/- The variables a making brings: each new when it is made and known afterwards, so no two are the same. Some every recursor binds, the others are one motive's or one case's own. -/
import recursors_all
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {m : Making} {block : WrittenBlock} {counts : List Nat} {level : Level} {found : List (List CaseFound)}

/-- From one table to a later one these variables were made: those of one's own, and those that are shared, which differ from each other and from the first. -/
structure Brings (before : List Term) (mine shared : List Int) (after : List Term) : Prop where
  later : Later (typedBy before) (typedBy after)
  news : ∀ key ∈ mine ++ shared, typedBy before key = none ∧ ∃ type, typedBy after key = some type
  apart : shared.Nodup
  differ : ∀ key ∈ mine, key ∉ shared
theorem Brings.none (later : Later (typedBy types) (typedBy types')) : Brings types [] [] types' := ⟨later, by simp, .nil, by simp⟩
theorem Later.unknown {before after : Hypotheses} {key : Int} (later : Later before after) (new : after key = none) : before key = none := by
  cases is : before key with
  | none => rfl
  | some type => rw [later is] at new; cases new
theorem Brings.then {a b c d : List Term} {mine shared mine' shared' : List Int} (one : Brings a mine shared b) (between : Later (typedBy b) (typedBy c)) (other : Brings c mine' shared' d) : Brings a (mine ++ mine') (shared ++ shared') d := by
  have clash {key : Int} (first : key ∈ mine ++ shared) (last : key ∈ mine' ++ shared') : False := by
    obtain ⟨-, type, known⟩ := one.news key first
    have := (other.news key last).1
    rw [between known] at this; cases this
  refine ⟨fun is => other.later (between (one.later is)), fun key among => ?_, List.nodup_append.mpr ⟨one.apart, other.apart, fun key first _ last same => clash (List.mem_append_right _ first) (List.mem_append_right _ (same ▸ last))⟩, fun key first last => ?_⟩
  · have either : key ∈ mine ++ shared ∨ key ∈ mine' ++ shared' := by simp only [List.mem_append] at among ⊢; grind
    rcases either with first | last
    · obtain ⟨new, type, known⟩ := one.news key first
      exact ⟨new, type, other.later (between known)⟩
    · obtain ⟨new, known⟩ := other.news key last
      have earlier : Later (typedBy a) (typedBy c) := fun is => between (one.later is)
      exact ⟨earlier.unknown new, known⟩
  · rcases List.mem_append.mp first with first | first <;> rcases List.mem_append.mp last with last | last
    · exact one.differ key first last
    · exact clash (List.mem_append_left _ first) (List.mem_append_right _ last)
    · exact clash (List.mem_append_right _ last) (List.mem_append_left _ first)
    · exact other.differ key first last
theorem Brings.until {mine shared : List Int} {last : List Term} (h : Brings types mine shared types') (more : Later (typedBy types') (typedBy last)) : Brings types mine shared last :=
  ⟨fun is => more (h.later is), fun key among => let ⟨new, type, known⟩ := h.news key among; ⟨new, type, more known⟩, h.apart, h.differ⟩
/-- One step after the other: all that the steps bring, and for each what was its own. -/
theorem Chained.brings {β : Type} {steps : Nat → List Term → List Term → β → Prop} {before last : List Term} {made : List β} {shared : β → List Int} {own : Nat → List Term → β → List Int → Prop} (h : Chained before steps made last)
    (each : ∀ {place t t' one}, steps place t t' one → ∃ mine, Brings t mine (shared one) t' ∧ own place t' one mine) :
    ∃ mines, Brings before mines (made.flatMap shared) last ∧ ∀ (place : Nat) one, made[place]? = some one → ∃ t' mine, own place t' one mine ∧ Later (typedBy t') (typedBy last) ∧ ∀ key ∈ mine, key ∈ mines := by
  induction h with
  | none later => exact ⟨[], .none later, by simp⟩
  | @next one made now now' last chain step later ih =>
    obtain ⟨mines, brings, told⟩ := ih
    obtain ⟨mine, new, owned⟩ := each step
    refine ⟨mines ++ mine, by simpa using (brings.then id new).until later, fun place other at_ => ?_⟩
    rcases Nat.lt_or_ge place made.length with low | high
    · rw [List.getElem?_append_left low] at at_
      obtain ⟨t', some_, is, more, within⟩ := told place other at_
      exact ⟨t', some_, is, fun is => later (new.later (more is)), fun key among => List.mem_append_left _ (within key among)⟩
    · have := (List.getElem?_eq_some_iff.mp at_).1
      obtain rfl : place = made.length := by simp at this; omega
      obtain rfl : one = other := by simpa using at_
      exact ⟨now', mine, owned, later, fun key among => List.mem_append_right _ among⟩
rests_on Chained.brings

/-! ### What a motive, a case and all of them bring -/

theorem Entrance.brings {term rest : Term} {entered : List (Int × Term)} (h : Entrance world types types' term entered rest) (later : Later (typedBy types) (typedBy types')) : Brings types [] (entered.map (·.1)) types' :=
  ⟨later, fun key among => by obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among; exact ⟨(h.news one inside).1, _, (h.news one inside).2⟩, h.apart, by simp⟩
/-- A motive's own: the indices of its type and a value of it. -/
def MotiveOwn (world : World) (m : Making) (block : WrittenBlock) (counts : List Nat) (level : Level) (place : Nat) (types : List Term) (motive : Int × Term) (mine : List Int) : Prop := ∃ types0 types1 indices major,
  mine = (indices ++ [(major, m.type place (variables_of indices))]).map (·.1) ∧ mine.Nodup ∧ EntersIndices world types0 m block counts place types1 indices ∧ Later (typedBy types1) (typedBy types) ∧ typedBy types major = some (m.type place (variables_of indices)) ∧
  typedBy types motive.1 = some motive.2 ∧ motive.2 = Term.over false (indices ++ [(major, m.type place (variables_of indices))]) (.sort level)
/-- The indices and a value are each a variable of its own. -/
theorem EntersIndices.apart {place : Nat} {indices : List (Int × Term)} {major : Int} {type : Term} (h : EntersIndices world types m block counts place types' indices) (new : typedBy types' major = none) : ((indices ++ [(major, type)]).map (·.1)).Nodup := by
  obtain ⟨_, _, _, -, -, enters, -⟩ := h
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨enters.apart, by simp, fun key among _ last same => ?_⟩
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  obtain rfl : _ = major := by simpa using last
  rw [← same, (enters.news one inside).2] at new; cases new
theorem MotiveAt.brings {place : Nat} {motive : Int × Term} (h : MotiveAt world m block counts level place types types' motive) : ∃ mine, Brings types mine [motive.1] types' ∧ MotiveOwn world m block counts level place types' motive mine := by
  obtain ⟨later, types1, types2, indices, major, enters, later1, later2, -, major_new, major_known, new, known, is, -⟩ := h
  refine ⟨_, ⟨later, fun key among => ?_, by simp, fun key among => ?_⟩, types, types1, indices, major, rfl, enters.apart major_new, enters, fun is => later2 (later1 is), later2 major_known, known, is⟩
  · obtain ⟨_, _, _, -, -, entrance, -, -, at_first⟩ := id enters
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with among | rfl | rfl
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      exact ⟨(entrance.news one inside).1, _, later2 (later1 (entrance.news one inside).2)⟩
    · exact ⟨at_first.unknown major_new, _, later2 major_known⟩
    · have onto : Later (typedBy types) (typedBy types2) := fun is => later1 (at_first is)
      exact ⟨onto.unknown new, _, known⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at among ⊢
    rintro rfl
    rcases among with among | same
    · obtain ⟨_, _, _, -, -, entrance, -⟩ := id enters
      obtain ⟨one, inside, same⟩ := List.mem_map.mp among
      have := later1 (entrance.news one inside).2
      rw [same, new] at this; cases this
    · rw [same, major_known] at new; cases new
theorem variables_new {term rest : Term} {entered : List (Int × Term)} (h : Entrance world types types' term entered rest) {key : Int} (among : key ∈ entered.map (·.1)) : typedBy types key = none ∧ ∃ type, typedBy types' key = some type := by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  exact ⟨(h.news one inside).1, _, (h.news one inside).2⟩
theorem Hypothesized.brings {entered : List (Int × Term)} {places : List Nat} {at_ : Nat} {one : Induction} (h : Hypothesized world m entered places at_ types types' one) : ∃ mine, Brings types mine [one.hypothesis.1] types' ∧ True := by
  obtain ⟨later, _, _, -, -, -, types1, _, _, first, _, -, -, -, -, -, -, -, new, known, -⟩ := h
  exact ⟨[], ⟨later, fun key among => by obtain rfl : key = one.hypothesis.1 := by simpa using among
                                         exact ⟨first.unknown new, _, known⟩, by simp, by simp⟩, trivial⟩
/-- A case's own: its fields and the hypotheses. -/
def MinorOwn (world : World) (m : Making) (block : WrittenBlock) (found : List (List CaseFound)) (place at_ : Nat) (types : List Term) (made : Term × Minor) (mine : List Int) : Prop :=
  mine = (made.2.fields ++ made.2.inductions.map (·.hypothesis)).map (·.1) ∧ mine.Nodup ∧ ∃ types0, MinorMade world m block found place at_ types0 types made
theorem MinorAt.brings {place at_ : Nat} {made : Term × Minor} (h : MinorAt world m block found place at_ types types' made) : ∃ mine, Brings types mine [made.2.premise.1] types' ∧ MinorOwn world m block found place at_ types' made mine := by
  obtain ⟨later, whole⟩ := h
  obtain ⟨_, _, facts, _, types1, types2, rest, -, -, -, -, -, enters, -, -, first, chain, -, -, later2, new, known, -⟩ := id whole
  obtain ⟨_, hypotheses, -⟩ := chain.brings (shared := fun one => [one.hypothesis.1]) (own := fun _ _ _ _ => True) Hypothesized.brings
  have mine_is : (made.2.fields ++ made.2.inductions.map (·.hypothesis)).map (·.1) = made.2.fields.map (·.1) ++ made.2.inductions.flatMap fun one => [one.hypothesis.1] := by
    simp only [List.map_append, List.map_map]; congr 1; induction made.2.inductions <;> simp_all
  have fields : Brings types (made.2.fields.map (·.1)) [] types1 := ⟨first, fun key among => variables_new enters (by simpa using among), .nil, by simp⟩
  have both := fields.then id hypotheses
  have within : ∀ key ∈ made.2.fields.map (·.1) ++ made.2.inductions.flatMap (fun one => [one.hypothesis.1]), typedBy types key = none ∧ ∃ type, typedBy types2 key = some type := fun key among => both.news key (by simp only [List.mem_append, List.nil_append] at among ⊢; grind)
  refine ⟨_, ⟨later, fun key among => ?_, by simp, fun key among => ?_⟩, rfl, ?_, types, whole⟩
  · rw [mine_is] at among
    rcases List.mem_append.mp among with among | among
    · obtain ⟨new, type, is⟩ := within key among
      exact ⟨new, type, later2 is⟩
    · obtain rfl : key = made.2.premise.1 := by simpa using among
      have onto : Later (typedBy types) (typedBy types2) := both.later
      exact ⟨onto.unknown new, _, known⟩
  · rw [mine_is] at among
    obtain ⟨-, type, is⟩ := within key among
    intro same
    obtain rfl : key = made.2.premise.1 := by simpa using same
    rw [is] at new; cases new
  · rw [mine_is]
    refine List.nodup_append.mpr ⟨enters.apart, hypotheses.apart, fun key among other last same => ?_⟩
    obtain ⟨-, type, is⟩ := variables_new enters among
    have := (hypotheses.news other (List.mem_append_right _ last)).1
    rw [← same, is] at this; cases this
/-- All cases of a type. -/
def MinorsOwn (world : World) (m : Making) (block : WrittenBlock) (found : List (List CaseFound)) (place : Nat) (types : List Term) (made : List (Term × Minor)) (mines : List Int) : Prop := (∃ type, block.types[place]? = some type ∧ made.length = type.cases.length) ∧
  ∀ (at_ : Nat) one, made[at_]? = some one → ∃ types' mine, MinorOwn world m block found place at_ types' one mine ∧ Later (typedBy types') (typedBy types) ∧ ∀ key ∈ mine, key ∈ mines
theorem MinorsAt.brings {place : Nat} {made : List (Term × Minor)} (h : MinorsAt world m block found place types types' made) : ∃ mine, Brings types mine (made.flatMap fun one => [one.2.premise.1]) types' ∧ MinorsOwn world m block found place types' made mine := by
  obtain ⟨-, chain, long⟩ := h
  obtain ⟨mines, brings, told⟩ := chain.brings (shared := fun one => [one.2.premise.1]) (own := MinorOwn world m block found place) MinorAt.brings
  exact ⟨mines, brings, long, told⟩
/-- What a making brings: what all recursors bind, and apart from it what each motive and each case has of its own. -/
theorem BindersMade.brings {parameters motives : List (Int × Term)} {made : List (List (Term × Minor))} (h : BindersMade world types m block counts level found parameters motives made types') :
    ∃ mines, Brings types mines ((parameters ++ motives ++ made.flatten.map (·.2.premise)).map (·.1)) types' ∧
      (∀ (place : Nat) motive, motives[place]? = some motive → ∃ types1 mine, MotiveOwn world { m with parameters } block counts level place types1 motive mine ∧ Later (typedBy types1) (typedBy types') ∧ ∀ key ∈ mine, key ∈ mines) ∧
      ∀ (place : Nat) row, made[place]? = some row → ∃ types1 mine, MinorsOwn world { m with parameters, motives } block found place types1 row mine ∧ Later (typedBy types1) (typedBy types') ∧ ∀ key ∈ mine, key ∈ mines := by
  obtain ⟨types1, types2, _, _, -, enters, -, -, first, chain, chains⟩ := h.parts
  obtain ⟨one, one_brings, one_told⟩ := chain.brings (shared := fun motive => [motive.1]) (own := MotiveOwn world { m with parameters } block counts level) MotiveAt.brings
  obtain ⟨two, two_brings, two_told⟩ := chains.brings (own := MinorsOwn world { m with parameters, motives } block found) MinorsAt.brings
  have singles {α : Type} {key : α → Int} (all : List α) : (all.flatMap fun one => [key one]) = all.map key := by induction all <;> simp_all
  have shared_is : (parameters ++ motives ++ made.flatten.map (·.2.premise)).map (·.1) = parameters.map (·.1) ++ (motives.flatMap fun motive => [motive.1]) ++ made.flatMap fun row => row.flatMap fun one => [one.2.premise.1] := by
    rw [singles (key := fun motive : Int × Term => motive.1), show (fun row : List (Term × Minor) => row.flatMap fun one => [one.2.premise.1]) = fun row => row.map (·.2.premise.1) from funext fun row => singles row]
    simp only [List.map_append, List.map_map, List.map_flatten, List.flatMap, Function.comp_def]
  refine ⟨_, shared_is ▸ ((enters.brings first).then id one_brings).then id two_brings, fun place motive at_ => ?_, fun place row at_ => ?_⟩
  · obtain ⟨t, mine, is, more, within⟩ := one_told place motive at_
    exact ⟨t, mine, is, fun is => two_brings.later (more is), fun key among => by simp [within key among]⟩
  · obtain ⟨t, mine, is, more, within⟩ := two_told place row at_
    exact ⟨t, mine, is, more, fun key among => by simp [within key among]⟩
rests_on BindersMade.brings
end Language.Kernel
