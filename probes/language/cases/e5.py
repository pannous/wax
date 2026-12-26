import re
from edit import edits
edits('patterns.lean',
("/-- Where a module has what its functions share. -/\n/-- What functions","/-- What functions"),
("structure Places where","/-- Where a module has what its functions share. -/\nstructure Places where"),
("slots.free place key ∧ place.toNat < size ∧ (slots.lookup key = none ∨ slots.lookup key = some (place, type)) then","slots.free place (.own key) ∧ place.toNat < size ∧ (slots.lookup (.own key) = none ∨ slots.lookup (.own key) = some (place, type)) then"),
("⟨_, _, known, type_is⟩","⟨_, Heap.case_frozen known, type_is⟩"),
)
