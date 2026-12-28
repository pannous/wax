import sys
D='/Volumes/Worktrees/language-proof/probes/language/blocks_next/knot/'
def edit(f,pairs):
    t=open(D+f).read()
    for a,b,n in pairs:
        assert t.count(a)==n,(f,a,t.count(a)); t=t.replace(a,b)
    open(D+f,'w').write(t)
edit('enrolled.lean',[
("  called : MapPlaces\ndef spread","  called : MapPlaces\n  /-- a promise may wait for its declaration -/\n  waits : Bool\ndef spread",1),
("/-- What stands in a part. An id","/-- A promise waits for this id's declaration. -/\ndef Roll.Waits (r : Roll) (world : World) (id : Int) : Prop := world.Assumes id ∧ r.waits = true\n/-- What stands in a part. An id",1),
("∀ id ∈ keys, world.Assumes id","∀ id ∈ keys, r.Waits world id",1),
("∀ other ∈ keys, world.Assumes other","∀ other ∈ keys, r.Waits world other",1),
("let ⟨before, known, assumed, blockless⟩ := all other among;","let ⟨⟨before, known, assumed, blockless⟩, waits⟩ := all other among;",1),
("⟨before, by rw [World.with_apart apart, known], assumed, by rw [World.with_block_apart apart, blockless]⟩⟩","⟨⟨before, by rw [World.with_apart apart, known], assumed, by rw [World.with_block_apart apart, blockless]⟩, waits⟩⟩",1),
])
edit('enrolling.lean',[
("∀ other ∈ keys, world.Assumes other","∀ other ∈ keys, r.Waits world other",1),
("world.declared id = some declared ∧ declared.kind = .postulate ∧ world.block id = none)) := by\n  obtain ⟨fields, there, is⟩ := h.facts .record\n  obtain ⟨keys, values, promised, all⟩","world.declared id = some declared ∧ declared.kind = .postulate ∧ world.block id = none ∧ r.waits = true)) := by\n  obtain ⟨fields, there, is⟩ := h.facts .record\n  obtain ⟨keys, values, promised, all⟩",1),
("    exact all _ (is.mp rfl)\n","    obtain ⟨⟨before, known, assumed, blockless⟩, waits⟩ := all _ (is.mp rfl)\n    exact ⟨before, known, assumed, blockless, waits⟩\n",1),
("    obtain ⟨_, known, _⟩ := each _ among\n","    obtain ⟨⟨_, known, _⟩, _⟩ := each _ among\n",1),
])
edit('admitting.lean',[("⟨place, before, rfl, known, assumed, blockless⟩","⟨place, before, rfl, known, assumed, blockless, -⟩",1)])
edit('licensing.lean',[
("(all : ∀ other ∈ keys, world.Assumes other)","(waits : r.waits = true) (all : ∀ other ∈ keys, r.Waits world other)",1),
("exact ⟨declared, known, assumed, blockless⟩","exact ⟨⟨declared, known, assumed, blockless⟩, waits⟩",1),
("theorem promise_comes (settled : world.Settled)","theorem promise_comes (waits : r.waits = true) (settled : world.Settled)",1),
("theorem promise_right (settled : world.Settled)","theorem promise_right (waits : r.waits = true) (settled : world.Settled)",1),
("promised_put known assumed free.2 all","promised_put known assumed free.2 waits all",1),
("promise_comes settled depth","promise_comes waits settled depth",1),
])
edit('given_ids.lean',[
("value = .object state.objects.length ∧ ids.length = names.length ∧\n","value = .object state.objects.length ∧ ids.length = names.length ∧ (r.waits = false → ∀ id ∈ ids, world.declared id = none) ∧\n",1),
("ids.length = done ∧ now.objects","ids.length = done ∧ (r.waits = false → ∀ id ∈ ids, world.declared id = none) ∧ now.objects",1),
("[], [], rfl, by simp [State.counting, write_objects]⟩ ?_⟩\n  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, rfl, rfl⟩","[], [], rfl, by simp, by simp [State.counting, write_objects]⟩ ?_⟩\n  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, rfl, new, rfl⟩",1),
("rfl | ⟨n, _, rfl, -⟩⟩","rfl | ⟨n, _, rfl, -, -, -, waits⟩⟩",1),
("⟨items, listed, -⟩ := enrolled.facts .log","⟨items, listed, -, known, -⟩ := enrolled.facts .log",1),
("  · rintro ⟨locals, _, _, _⟩ ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, long, rfl⟩\n    turning [ids_is]\n    exact ⟨ids, by simpa using long, rfl⟩","  · rintro ⟨locals, _, _, _⟩ ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, long, new, rfl⟩\n    turning [ids_is]\n    exact ⟨ids, by simpa using long, new, rfl⟩",1),
])
edit('together.lean',[
("rintro _ _ ⟨ids, more1, rfl, ids_long, rfl⟩","rintro _ _ ⟨ids, more1, rfl, ids_long, ids_new, rfl⟩",1),
("ids.length = names.length → (r.seen now.objects)[given]?","ids.length = names.length → (r.waits = false → ∀ id ∈ ids, world.declared id = none) → (r.seen now.objects)[given]?",2),
("grown.enrolled⟩) ids_long ids_there","grown.enrolled⟩) ids_long ids_new ids_there",1),
])
