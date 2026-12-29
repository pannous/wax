(module
  (type $bytes (array (mut i8)))
  (type $cell (struct (field (ref $bytes)) (field (ref null $cell))))
  (global $kept (mut (ref null $cell)) (ref.null $cell))
  ;; a megabyte of small values, kept in one list or dropped; the last one is the sample
  (func (export "megabyte") (param $keep i32) (result anyref)
    (local $left i32) (local $cell (ref null $cell))
    (local.set $left (i32.const 1000))
    (loop $next
      (local.set $cell (struct.new $cell
        (array.new $bytes (i32.const 1) (i32.const 1000))
        (if (result (ref null $cell)) (local.get $keep) (then (global.get $kept)) (else (ref.null $cell)))))
      (if (local.get $keep) (then (global.set $kept (local.get $cell))))
      (br_if $next (local.tee $left (i32.sub (local.get $left) (i32.const 1)))))
    (local.get $cell))
  (func (export "drop") (global.set $kept (ref.null $cell))))
