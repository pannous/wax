from edit import edits
edits("wasm/forms.lean",('''  | "optional_value", [a] => .value a
''','''  | "optional_value", [.nothing] => .stopped "a value that is missing"
  | "optional_value", [a] | "box", [a] => .value a
'''))
edits("wasm/instructions.lean",
('''  /- a cast gives its own value,''','''  | .REF_AS_NON_NULL => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧ ((r = .REF_NULL_ADDR ∧ given = [.TRAP]) ∨ (r ≠ .REF_NULL_ADDR ∧ given = [value]))
  /- a cast gives its own value,'''),
('''    case nop =>''','''    case ref_as_non_null_null => exact ⟨_, _, rfl, by assumption, rfl, .inl ⟨by assumption, rfl⟩⟩
    case ref_as_non_null_addr => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case nop =>'''))
edits("wasm/calls.lean",
("| list (item : Ty) | function","| list (item : Ty) | optional (item : Ty) | function"),
("""(closures : List (String × Closure)) : List typeidx :=
  cases.map (·.2.place) ++ (closing.toList ++ closures.filterMap (·.2.kept))""","""(closures : List (String × Closure)) (boxes : List (Ty × typeidx)) : List typeidx :=
  cases.map (·.2.place) ++ (closing.toList ++ (closures.filterMap (·.2.kept) ++ boxes.map (·.2)))"""),
("those of the cases, of the functions as values and of what these keep.","those of the cases, of the functions as values, of what these keep and of the boxes."),
("""  base : u32
""","""  base : u32
  /-- the structs that hold an int or a truth where it may be missing, by its type -/
  boxes : List (Ty × typeidx)
"""),
("frozenOf cases closing closures","frozenOf cases closing closures boxes",2),
("frozenOf heap.cases heap.closing heap.closures","frozenOf heap.cases heap.closing heap.closures heap.boxes"),
("  List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, lookup_mem known, kept⟩))","""  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, lookup_mem known, kept⟩)))
theorem Heap.box_frozen {heap : Heap functions} {item : Ty} (known : heap.boxes.lookup item = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, lookup_mem known, rfl⟩)))"""),
)
edits("wasm/standing.lean",
("""      Stands heap s (.function made.kind) (.function key held) [.ref (.REF_STRUCT_ADDR address)]
""","""      Stands heap s (.function made.kind) (.function key held) [.ref (.REF_STRUCT_ADDR address)]
  /-- a value that may be missing: no reference, or a box with it -/
  | absent : Stands heap s (.optional item) .nothing [.ref .REF_NULL_ADDR]
  | boxed : heap.boxes.lookup item = some place → heap.types place = some type → s.STRUCTS[address]? = some ⟨type, #[.val v]⟩ → item = .int ∨ item = .truth → Stands heap s item value [v] →
      Stands heap s (.optional item) value [.ref (.REF_STRUCT_ADDR address)]
"""),
("""  | closure known kept closing typed inner_typed there inside names size _ ih =>
""","""  | absent => exact .absent
  | boxed known typed there plain _ ih => exact .boxed known typed (later.2.2.2.1 _ _ there ⟨_, Heap.box_frozen known, typed⟩) plain ih
  | closure known kept closing typed inner_typed there inside names size _ ih =>
"""),
)
edits("wasm/patterns.lean",
("""  root : typeidx
""","""  /-- The structs that hold an int or a truth where it may be missing, by its type. -/
  boxes : List (Ty × typeidx)
  root : typeidx
"""),
("""  refuses : ∀ code""","""  boxes : places.boxes = heap.boxes
  boxed : ∀ (item : Ty) place, heap.boxes.lookup item = some place → heap.Closed m place 1
  refuses : ∀ code"""),
)
edits("wasm/compiled.lean",
("""  /-- an operation a function of the module does -/""","""  /-- a value that may be missing: missing, there, whether it is there, and the value there; a type whose values are always there asks nothing -/
  | absent : m.boxes.lookup item = some box → Compiled m size gives last labels slots [.nothing] [.optional item] [.REF_NULL none_type] slots
  | boxed : Compiled m size gives false labels slots [form] [item] code after → m.boxes.lookup item = some box → item = .int ∨ item = .truth →
      Compiled m size gives last labels slots [.prim "box" [form]] [.optional item] (code ++ [.STRUCT_NEW box]) after
  | missing : Compiled m size gives false labels slots [form] [.optional item] code after → Compiled m size gives last labels slots [.prim "ref.is_null" [form]] [.truth] (code ++ [.REF_IS_NULL]) after
  | opened : Compiled m size gives false labels slots [form] [.optional item] code after → m.boxes.lookup item = some box →
      Compiled m size gives last labels slots [.prim "optional_value" [form]] [item] (code ++ [.REF_AS_NON_NULL, .STRUCT_GET none box 0]) after
  | there : Compiled m size gives false labels slots [form] [type] code after → type ≠ .nothing → (∀ item, type ≠ .optional item) → Compiled m size gives last labels slots [.prim "optional_value" [form]] [type] code after
  /-- an operation a function of the module does -/"""),
("| raise _ _ ih | same _ _ ih => exact ih","| raise _ _ ih | same _ _ ih | boxed _ _ _ ih | missing _ ih | opened _ _ ih | there _ _ _ ih => exact ih"),
)
