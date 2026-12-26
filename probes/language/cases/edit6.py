exec(open("../edit5.py").read().split('edit("calls"')[0])
S="(fun _ is => is.as rfl rfl)"
edit("spans",[("(globals_same : after.GLOBALS = s.GLOBALS) (there","(globals_same : after.GLOBALS = s.GLOBALS) (still : ∀ world, heap.outside s world → heap.outside after world) (there"),
 ("held.shared_later later globals_same⟩","held.shared_later later globals_same, still _ held.outside⟩"),
 ("held.relisted ready later rfl rfl there","held.relisted ready later rfl rfl "+S+" there"),
 ("(.inl rfl) fun i value is => ?_)\n    (fun {_ span'}","(.inl rfl) fun i value is => ?_)\n    "+S+" (fun {_ span'}")])
