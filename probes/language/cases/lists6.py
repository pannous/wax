exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('standing.lean',[
("span.count.toNat = items.length → span.stop ≤ held.FIELDS.size →","held.FIELDS.size < 2 ^ 32 → (∀ field ∈ held.FIELDS, ∃ v, field = .val v) → span.count.toNat = items.length → span.stop ≤ held.FIELDS.size →"),
("  | list spans own there count room shares start holds =>","  | list spans own there few plain count room shares start holds =>"),
("own (same.trans there) count room","own (same.trans there) few plain count room")])
