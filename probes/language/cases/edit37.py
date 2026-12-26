exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("decoded",[
("  let [operation, list] := (withoutPlaces name).splitOn \" \" | none\n","  if withoutPlaces name = memoryHeld then return (memoryHeld, ⟨UInt32.ofNat place, [.int], .nothing⟩)\n  let [operation, list] := (withoutPlaces name).splitOn \" \" | none\n"),
])
