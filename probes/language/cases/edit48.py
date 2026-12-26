exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("compiled",[
('''  operator : String → Option (String × Nat)''','''  operator : String → List Form → Option Form'''),
('''  | word : m.operator key = some (operation, forms.length) → Compiled m size gives false labels slots [.prim operation forms] [type] code after →''',
'''  | word : m.operator key forms = some form → Compiled m size gives false labels slots [form] [type] code after →'''),
('''/-- A block's first statement put before it. -/''','''/-- Whether a pattern asks at most for a case, whatever its parts are, and so gives nothing a name. -/
def nameless : Pattern → Bool
  | .any => true
  | .case _ parts => parts.all (· matches .any)
  | _ => false
theorem nothing_held : ∀ {patterns : List Pattern} {parts : List Value} {held}, patterns.all (· matches .any) = true → Pattern.allHeld patterns parts = some held → held = []
  | [], [], _, _, is => by simpa [Pattern.allHeld] using is.symm
  | [], _ :: _, _, _, is | _ :: _, [], _, _, is => by simp [Pattern.allHeld] at is
  | pattern :: patterns, part :: parts, held, all, is => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    cases pattern <;> simp at all
    simp only [Pattern.allHeld, Pattern.held] at is
    split at is <;> cases is
    next one more first rest => cases first; rw [nothing_held (by simpa using all) rest]; rfl
theorem nameless_chosen : ∀ {patterns : List Pattern} {results : List Form} {value : Value} {held result}, patterns.all nameless = true → results.all (· matches .number _) = true → chosen patterns results value = some (held, result) →
    held = [] ∧ ∃ n, result = .number n
  | [], _, _, _, _, _, _, is | _ :: _, [], _, _, _, _, _, is => by simp [chosen] at is
  | pattern :: patterns, one :: results, value, held, result, plain, numbers, is => by
    simp only [List.all_cons, Bool.and_eq_true] at plain numbers
    simp only [chosen] at is
    split at is
    · next found =>
      cases is
      refine ⟨?_, by cases one <;> simp at numbers; exact ⟨_, rfl⟩⟩
      cases pattern <;> simp only [nameless, Bool.false_eq_true, false_and] at plain
      · simpa [Pattern.held] using found.symm
      · cases value <;> simp only [Pattern.held] at found <;> try cases found
        split at found <;> try cases found
        exact nothing_held plain.1 found
    · exact nameless_chosen plain.2 numbers.2 is
/-- A call of a function that picks a number by its parameter's case ends as the match of what it is given does. -/
theorem pick_ends {name parameter : String} {patterns : List Pattern} {results : List Form} {form : Form} {state after : State} {ending : Language.Forms.Outcome}
    (known : program.function key = some ⟨name, [parameter], .fits (.name parameter) patterns results⟩) (plain : patterns.all nameless = true) (numbers : results.all (· matches .number _) = true)
    (h : Language.Forms.Ends program state (.fits form patterns results) after ending) : Language.Forms.Ends program state (.call key [form]) after ending := by
  obtain ⟨ended, d, run⟩ := h
  cases d with
  | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
  | succ d =>
    unfold Language.Forms.run at run
    simp only at run
    split at run
    · next between value inner =>
      have given : Give program state [form] between [value] := .cons ⟨by simp, d, inner⟩ .nil
      have read : Language.Forms.Ends program { between with locals := [parameter].zip [value] } (.name parameter) { between with locals := [parameter].zip [value] } (.value value) := .name (by simp [State.read, List.lookup])
      split at run
      · next held result picked =>
        obtain ⟨rfl, n, rfl⟩ := nameless_chosen plain numbers picked
        cases d with
        | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
        | succ d =>
          cases run
          exact .call given known rfl (.fits read picked .number) (by simp [called])
      · next picked =>
        cases run
        obtain ⟨_, a, ran⟩ := read
        exact .call given known rfl ⟨by simp, a + 1, by simp only [Language.Forms.run, ran, picked]⟩ (by simp [called])
    · next ending' other =>
      refine (Language.Forms.Stops.call (Language.Forms.Ends.stops ⟨ended, d, run⟩ ?_)).ends
      rintro value rfl
      exact other _ _ run

/-- A block's first statement put before it. -/'''),
])
edit("sound",[
('''  operator : ∀ key operation, signatures.operator key = some operation → ∃ name parameters, parameters.Nodup ∧ parameters.length = operation.2 ∧
    program.function key = some ⟨name, parameters, .prim operation.1 (parameters.map .name)⟩
''','''  /-- a call that stands in the code as what the function does ends as that does -/
  operator : ∀ key forms form, signatures.operator key forms = some form → ∀ state after ending, Language.Forms.Ends program state form after ending → Language.Forms.Ends program state (.call key forms) after ending
'''),
('''    obtain ⟨name, parameters, apart, count, known⟩ := carries.operator _ _ known
    refine (ih low ready good h).then (fun stop => (word_ends known apart count stop.ends).stops''','''    have same := carries.operator _ _ _ known
    refine (ih low ready good h).then (fun stop => (same _ _ _ stop.ends).stops'''),
('''.cons (word_ends known apart count give1.ends) .nil, value.all, later1''','''.cons (same _ _ _ give1.ends) .nil, value.all, later1'''),
])
edit("checks",[
('''match m.constant key, forms, m.operator key with''','''match m.constant key, forms, (m.operator key forms).bind fun form => own false labels slots [form] code with'''),
('''      | _, forms, some (operation, count) => match own false labels slots [.prim operation forms] code with
        | some ([type], after, rest) => if count = forms.length then some ([type], after, rest) else none
        | _ => none
''','''      | _, _, some ([type], after, rest) => some ([type], after, rest)
'''),
('''def operatorOf (program : Program) (key : String) : Option (String × Nat) := match program.function key with
  | some ⟨_, parameters, .prim operation forms⟩ =>
    if parameters.Nodup ∧ forms.length = parameters.length ∧ (parameters.zip forms).all (fun (name, form) => named form == some name) then some (operation, parameters.length) else none
''','''def operatorOf (program : Program) (key : String) (given : List Form) : Option Form := match program.function key with
  | some ⟨_, parameters, .prim operation forms⟩ =>
    if parameters.Nodup ∧ forms.length = parameters.length ∧ (parameters.zip forms).all (fun (name, form) => named form == some name) ∧ parameters.length = given.length then some (.prim operation given) else none
  | some ⟨_, [parameter], .fits (.name subject) patterns results⟩ => match given with
    | [form] => if subject = parameter ∧ patterns.all nameless = true ∧ results.all (· matches .number _) = true then some (.fits form patterns results) else none
    | _ => none
'''),
('''/-- A function that is one operation on its parameters in turn, and their number. -/''','''/-- What a call stands for in the code, of a function that is one operation on its parameters in turn or picks a number by its parameter's case. -/'''),
('''theorem operatorOf_is (h : operatorOf program key = some operation) : ∃ name parameters, parameters.Nodup ∧ parameters.length = operation.2 ∧
    program.function key = some ⟨name, parameters, .prim operation.1 (parameters.map .name)⟩ := by
  unfold operatorOf at h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  next is => exact ⟨_, _, is.1, rfl, by rw [found, all_named is.2.1 is.2.2]⟩
''','''theorem operatorOf_is (h : operatorOf program key given = some form) {state after : Language.Forms.State} {ending : Outcome} (ends : Ends program state form after ending) : Ends program state (.call key given) after ending := by
  unfold operatorOf at h
  split at h <;> try cases h
  · next found =>
    split at h <;> cases h
    next is => exact word_ends (by rw [found, all_named is.2.1 is.2.2.1]) is.1 is.2.2.2 ends
  · next found =>
    split at h <;> try cases h
    split at h <;> cases h
    next is => obtain ⟨rfl, plain, numbers⟩ := is; exact pick_ends found plain numbers ends
'''),
('''  operator _ _ known := operatorOf_is (program := program) known''','''  operator _ _ _ known _ _ _ ends := operatorOf_is (program := program) known ends'''),
])
edit("decoded",[
('''match operatorOf program key, constantOf program key with
        | some (operation, _), _ => needs written depth (.prim operation forms)''','''match operatorOf program key forms, constantOf program key with
        | some form, _ => needs written depth form'''),
])
