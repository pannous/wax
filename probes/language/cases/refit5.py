exec(open('../refit4.py').read().split("edit('forms.lean'")[0])
edit('compiled.lean',[(" → body.writes key = false →"," → body.writes key = false ∧ body.writes (limitOf key) = false →"),
("theorem counting_grows","""theorem limitOf_other : limitOf key ≠ key := by
  intro same
  have := congrArg String.length same
  simp only [limitOf, String.length_append] at this
  have some : ("·limit" : String).length = 6 := by decide
  omega
theorem counting_grows""")])
edit('rows.lean',[("/-- The machine's result and the guards' word: where","""/-- A small int is its own word. -/
theorem Heap.small_word (ready : heap.ready s) (one : heap.holds s word n) (small : Small n) : word.toBitVec.toInt = n := by
  have same : (UInt64.ofBitVec (BitVec.ofInt 64 n)).toBitVec.toInt = n := by
    rw [UInt64.toBitVec_ofBitVec, BitVec.toInt_ofInt]
    unfold Small at small
    simp only [Int.bmod]; omega
  rw [(heap.one_word ready one ((heap.small ready (by rw [same]; exact small)).mpr same)).mpr rfl, same]

/-- The machine compares a small int with any int that is not too low as numbers: a big one's word is above every small one's. -/
theorem Heap.reached (ready : heap.ready s) (one : heap.holds s at_ i) (small : Small i) (two : heap.holds s limit n) (enough : -2 ^ 62 ≤ n) :
    irelop_i64 (.GE .S) at_ limit = boolToU32 !decide (i < n) := by
  show boolToU32 (decide (int64_signed at_ ≥ int64_signed limit)) = _
  rw [signed_int, signed_int, heap.small_word ready one small]
  congr 1
  have is : i ≥ limit.toBitVec.toInt ↔ ¬ i < n := by
    by_cases low : Small n
    · rw [heap.small_word ready two low]; omega
    · have least := heap.range ready two
      have big : ¬ Small limit.toBitVec.toInt := fun is => low ((heap.small ready is).mp two ▸ is)
      unfold Small at *; omega
  simp [is]

/-- The machine's result and the guards' word: where""")])
s=open('sound.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a[:100],s.count(a)); s=s.replace(a,b)
r("  | leave found inside is =>\n",'''  | @count _ limit one between key limit_place place body type round after last asked limit_takes place_takes round_is alone cond_ih body_ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (cond_ih low ready good h).then .count fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | @int word n holds =>
    by_cases enough : Language.Forms.leastLimit ≤ n
    rotate_left
    · exact .inr (.inr (.inr ⟨state1, .inl ⟨_, (Language.Forms.Ends.count_unsaid give1.ends enough).stops (by simp), rfl, .unsaid rfl⟩⟩))
    have good3 := (good1.write limit_takes.1 limit_takes.2.1 (.int holds)).write place_takes.1 place_takes.2.1 (.int ((heap.small (word := 0) later1.1 (by unfold Small; decide)).mpr rfl))
    have h := straight_ends (code := [.LOCAL_SET limit_place, .CONST (.I64 0), .LOCAL_TEE place, .DROP]) (stack' := stack)
      (by simp only [List.singleton_append, straight, good1.size_is, size_set, limit_takes.2.1, place_takes.2.1, ite_true]) (by simpa only [count_code, List.append_assoc] using h)
    obtain ⟨least, mid, inside, given, less, run, leaves, h⟩ := block_ends h
    let kept (d : Nat) (state : State) : Prop := (∃ i : Int, state.read key = some (.int i) ∧ 0 ≤ i ∧ i + d ≤ 2 ^ 62) ∧ state.read (limitOf key) = some (.int n)
    have place_known : (counting between key limit_place place).lookup key = some (place, .int) := by simp [counting]
    have limit_known : (counting between key limit_place place).lookup (limitOf key) = some (limit_place, .int) := by
      simp [counting, List.lookup_cons, beq_eq_false_iff_ne.mpr limitOf_other]
    have free : (counting between key limit_place place).free place key := by
      intro entry member same
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact place_takes.1 entry member same
    have stands {state : State} {s locals name at_ i} (good : Good heap size (counting between key limit_place place) state s locals) (known : (counting between key limit_place place).lookup name = some (at_, .int)) (is : state.read name = some (.int i)) :
        ∃ word, At locals at_ (int64 word) ∧ heap.holds s word i := by
      obtain ⟨_, _, read, there, stands⟩ := good.holds _ _ _ known
      cases read.symm.trans is
      cases stands with | int holds => exact ⟨_, there, holds⟩
    have rounds := loop_meets (last := last) (isOpen := true) (labels := _) (condition := .prim "int.lt" [.name key, .name (limitOf key)]) (body := .block [.set key (.prim "int.add" [.name key, .number 1]), body])
      (test := count_done limit_place place) (round := count_up place ++ round) (between := counting between key limit_place place) (type := type) (after := after) kept
      (fun lower ⟨⟨i, at_, from_, to⟩, more⟩ => ⟨⟨i, at_, from_, by omega⟩, more⟩)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨l, at_limit, l_is⟩ := stands good limit_known more
        obtain ⟨_, rfl⟩ := run.some
        refine .inl ⟨_, state, s, locals, Language.Forms.counted_asks at_ more, .same ready, good, straight_ends (stack := []) (code := count_done limit_place place) ?_ run⟩
        rw [count_done, straight_get at_place, straight_get at_limit, ← heap.reached ready p_is (by unfold Small; omega) l_is enough]; rfl)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨_, rfl⟩ := run.some
        have p_small := heap.small_word ready p_is (by unfold Small; omega)
        have up : (p + 1).toBitVec.toInt = i + 1 := by
          rw [UInt64.toBitVec_add, sum_exact (by rw [p_small]; unfold Small; omega) (by unfold Small; decide), p_small]; rfl
        have good := good.write free place_takes.2.1 (.int ((heap.small ready (by rw [up]; unfold Small; omega)).mpr up))
        have run := straight_ends (stack := []) (stack' := []) (locals' := locals.set! place.toNat (some (int64 (p + 1)))) (code := count_up place)
          (by rw [count_up, straight_get at_place]; simp only [straight, binopTyped]; simp [good.size_is.symm, size_set, ← good.size_is] ) (by simpa only [List.append_assoc] using run)
        have give : Give program state [_] _ [_] := .cons (Language.Forms.counted_up at_) .nil
        exact (body_ih low ready (good.fewer fun h => lookup_grows (.inr place_known) h) run).from (.same ready) (give_block give) (stops_block give) rfl)
      (fun ⟨⟨i, at_, more⟩, to⟩ ends => by obtain ⟨rfl, _⟩ := ends.same (Language.Forms.counted_asks at_ to); exact ⟨⟨i, at_, more⟩, to⟩)
      (fun {d state state' ending} ⟨⟨i, at_, from_, more⟩, to⟩ ends => by
        have ends := ends.rest (Language.Forms.counted_up at_)
        refine ⟨⟨i + 1, by rw [ends.keeps alone.1, Language.Forms.read_write, ite_eq_left rfl], by omega, by omega⟩, ?_⟩
        rw [ends.keeps alone.2, Language.Forms.write_keeps limitOf_other.symm, to])
      nofun id round_is.grows least (by omega) later1.1 good3
      ⟨⟨0, by rw [Language.Forms.read_write, ite_eq_left rfl], by omega, by omega⟩, by rw [Language.Forms.write_keeps limitOf_other.symm, Language.Forms.read_write, ite_eq_left rfl]⟩
      (by simpa only [List.append_assoc] using run)
    have grows : ∀ {name entry}, between.lookup name = some entry → (counting between key limit_place place).lookup name = some entry := counting_grows limit_takes place_takes
    rcases rounds with ⟨_, state', s', locals', ends, later, good, rfl, below, rfl⟩ | meets
    · cases leaves with
      | here none =>
        cases List.length_eq_zero_iff.mp none
        exact .inl ⟨state', s', locals', _, [], .cons (.count give1.ends enough ends) .nil, .cons .nothing .nil, later1.trans later, good.fewer grows, h.higher (Nat.le_of_lt less)⟩
      | outer no => simp at no
    · exact ((meets.arm (result := none) (kept_values run values_nil) leaves h grows).higher (Nat.le_of_lt less)).from later1 (fun give => .cons (.count give1.ends enough give.ends) .nil)
        (fun stop => (Language.Forms.Ends.count give1.ends enough stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | leave found inside is =>
''')
r("ending, defined, fits, ends, later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩ := calls _ low known at_address later1.1 good1.objects stand1 h\n","""ending, defined, fits, ends, said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩⟩ := calls _ low known at_address later1.1 good1.objects stand1 h
    · have called := Language.Forms.Ends.call give1 defined fits ends (by simp [said])
      exact .inr (.inr (.inr ⟨_, .inl ⟨_, (said ▸ called).stops (by simp), rfl, .unsaid rfl⟩⟩))
""")
r("    refine .inr (.inr ⟨state1, _, _, address, _,","    refine .inr (.inr (.inl ⟨state1, _, _, address, _,")
r("fun body done ending out defined fits ends is comes => ⟨{ done with locals := state1.locals }, rfl, ?_⟩⟩)","fun body done ending out defined fits ends is comes => ⟨{ done with locals := state1.locals }, rfl, ?_⟩⟩))")
r("    | stopped => exact .inl ⟨_, called.stops (by simp), rfl, .stopped⟩\n","    | stopped => exact .inl ⟨_, called.stops (by simp), rfl, .stopped⟩\n    | unsaid is => exact .inl ⟨_, called.stops (by simp), rfl, .unsaid is⟩\n")
r(": ∀ d, CallsMeet program heap m signatures d := by",": ∀ d ≤ 2 ^ 62, CallsMeet program heap m signatures d := by")
r("  | _ d lower =>\n  intro key signature address","  | _ d lower =>\n  intro short key signature address")
r("compiled_meets carries (fun e at_most => lower e (Nat.lt_of_le_of_lt at_most less))","compiled_meets carries (by omega) (fun e at_most => lower e (Nat.lt_of_le_of_lt at_most less) (by omega))")
r("    ⟨state', key', signature', address', values', vs', kind, below, known', same_type, at_address', stand', held', later, same, go⟩\n","    ⟨state', key', signature', address', values', vs', kind, below, known', same_type, at_address', stand', held', later, same, go⟩ | ⟨done, said⟩\n")
r("lower height less known'","lower height less (by omega) known'")
r("ending, defined', fits, ends, later2, held2, comes⟩","ending, defined', fits, ends, comes⟩")
r("    rcases comes with ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩\n","""    rcases comes with said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩
    · obtain ⟨done, ending', _, ends', is'⟩ := answered (said ▸ .unsaid rfl)
      exact ⟨body, done, s, ending', defined, by omega, ends', .inl (is'.trans said)⟩
""")
i=s.index("theorem calls_meet"); j=s.index("/-- What a call from outside answers"); c=s[i:j]
import re
c=c.replace("give.ends, later, good.objects, .inl ⟨_, _, rfl, value, (valued _ (value.size.trans gives_size.symm) (.inl (by simpa using same))).higher (by omega)⟩⟩","give.ends, .inr ⟨later, good.objects, .inl ⟨_, _, rfl, value, (valued _ (value.size.trans gives_size.symm) (.inl (by simpa using same))).higher (by omega)⟩⟩⟩")
c=c.replace("stop.ends, later, held, .inl ⟨_, _, rfl, stands, (valued _ (stands.size.trans gives_size.symm) (.inr ⟨_, rfl⟩)).higher (by omega)⟩⟩","stop.ends, .inr ⟨later, held, .inl ⟨_, _, rfl, stands, (valued _ (stands.size.trans gives_size.symm) (.inr ⟨_, rfl⟩)).higher (by omega)⟩⟩⟩")
c=c.replace("stop.ends, later, held, .inr ⟨rfl, by rw [fell.comes.called]; exact fell⟩⟩","stop.ends, .inr ⟨later, held, .inr ⟨rfl, by rw [fell.comes.called]; exact fell⟩⟩⟩")
c=c.replace("ends', later.trans later2, objects ▸ held2, .inl ⟨value, vs2, is'.trans is, same_type ▸ stands, h.higher (by omega)⟩⟩","ends', .inr ⟨later.trans later2, objects ▸ held2, .inl ⟨value, vs2, is'.trans is, same_type ▸ stands, h.higher (by omega)⟩⟩⟩")
c=c.replace("ends', later.trans later2, objects ▸ held2, .inr ⟨rfl, is' ▸ fell⟩⟩","ends', .inr ⟨later.trans later2, objects ▸ held2, .inr ⟨rfl, is' ▸ fell⟩⟩⟩")
c=c.rstrip()+"""
  · rcases said with ⟨ending, stop, is, _⟩ | ⟨_, _, no, _⟩
    · exact ⟨body, done, s, ending, defined, by omega, stop.ends, .inl is⟩
    · cases no

"""
s=s[:i]+c+s[j:]
r("(run : Steps start stop) (final","(run : Takes steps start stop) (short : steps < 2 ^ 62) (final")
r("∧ Held heap after.objects stop.1.1 ∧ Answered heap stop.1.1 signature.gives ending result := by","∧\n      (ending ≠ .stuck Language.Forms.unsaid → Held heap after.objects stop.1.1 ∧ Answered heap stop.1.1 signature.gives ending result) := by")
r("  obtain ⟨d, ends⟩ := (ends_of_steps run final).within\n","  have ends := ends_of_steps run final\n")
r("ending, defined, fits, means, later, held, ⟨value, vs', is, stands, h⟩ | ⟨there, fell⟩⟩ := calls_meet carries d (under","ending, defined, fits, means, said | ⟨later, held, ⟨value, vs', is, stands, h⟩ | ⟨there, fell⟩⟩⟩ := calls_meet carries _ (by omega) (under")
r("  · obtain ⟨there, same⟩ := ends_done h\n    refine ⟨_, .value value,","  · exact ⟨_, _, Language.Forms.runs_of_ends defined fits means (by simp [said]), fun no => absurd said no⟩\n  · obtain ⟨there, same⟩ := ends_done h\n    refine ⟨_, .value value,")
r("(by simp [is]), there ▸ held, ?_⟩","(by simp [is]), fun _ => ⟨there ▸ held, ?_⟩⟩")
r("fell.comes.ends, there ▸ held, ?_⟩","fell.comes.ends, fun _ => ⟨there ▸ held, ?_⟩⟩")
r("    and the store's objects are what the forms leave. -/","    and the store's objects are what the forms leave. Of a run of 2^62 steps and more, over a century at a step a nanosecond,\n    nothing is said, for a counted loop counts in a machine word; nor of one that counts to a limit below every word. -/")
open('sound.lean','w').write(s)
