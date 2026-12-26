import re
from edit import edits
edits('records.lean',("(own : Own heap.cases heap.holder","(own : Own heap.frozen heap.holder"))
edits('compiled.lean',
("[.function name] code between → m.kinds.lookup name = some kind","[.function word] code between → m.kinds.lookup word = some kind"),
("((.asked depth, place, .function name) :: between) arguments kind.takes","((.asked depth, place, .function word) :: between) arguments kind.takes"),
("type ≠ .nothing → after.free place key →","type ≠ .nothing → after.free place (.own key) →"),
)
edits('calls.lean',("theorem Ty.fits_plain","instance {type wider : Ty} : Decidable (type.fits wider) := by unfold Ty.fits; split <;> infer_instance\ntheorem Ty.fits_plain"))
