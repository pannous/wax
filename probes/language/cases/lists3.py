exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('standing.lean',[("  | object : s.placed[place]? = some (address, type) → Stands heap s type (.object place) [.ref (.REF_STRUCT_ADDR address)]\n",
"""  | record : s.placed[place]? = some (address, .record word) → Stands heap s (.record word) (.object place) [.ref (.REF_STRUCT_ADDR address)]
  | list : s.placed[place]? = some (address, .list item) → Stands heap s (.list item) (.object place) [.ref (.REF_STRUCT_ADDR address)]
"""),("  | object there => exact .object (later.2.2.2.2 _ _ there)\n","  | record there => exact .record (later.2.2.2.2 _ _ there)\n  | list there => exact .list (later.2.2.2.2 _ _ there)\n")])
