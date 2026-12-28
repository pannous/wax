import beside
namespace Language.Kernel
open Language.Forms
example (s : Site) (b r : Nat) (x y : Object) (o : List (Nat × Object)) : s.by ((b,x)::(r,y)::o) = s.with (b :: r :: o.map (·.1)) := rfl
example (s : Site) (b r : Nat) (x y : Object) (o : List (Nat × Object)) (world types objects) (h : Stands world types (s.by ((b,x)::(r,y)::o)) objects) : Stands world types (s.with (b :: r :: o.map (·.1))) objects := h
example (s : Site) (b r : Nat) (x y : Object) (o : List (Nat × Object)) (world types objects) (h : Stands world types (s.by ((b,x)::(r,y)::o)) objects) : Since world types (s.with (b :: r :: o.map (·.1))) objects types objects := .here h
