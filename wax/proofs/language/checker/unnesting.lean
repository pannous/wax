/- What a nested block's terms become when each container has a type of the block: `unnested` (wax/kernel/nested.wax). -/
import nesting
import mapping
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-! ### What a nested term becomes -/

/-- A term with a type of the block for each container that has one: the variable of that type, applied to the block's parameters and to the rest of the container's arguments. A binder is gone into with a variable of its own, of its type as it becomes. -/
inductive Unnests (nesting : Nesting) (hypotheses : Hypotheses) : Term → Term → Prop
  | same (term : Term) : Unnests nesting hypotheses term term
  | container {key : Int} {container : Term} (rest : List Term) (added : (key, container) ∈ nesting.added) : Unnests nesting hypotheses (container.applied rest) ((Term.free key).applied (nesting.parameters.map (fun one => .free one.1) ++ rest))
  | apply {a b a' b' : Term} : Unnests nesting hypotheses a a' → Unnests nesting hypotheses b b' → Unnests nesting hypotheses (.apply a b) (.apply a' b')
  | projection {of of' : Term} (owner field : Int) : Unnests nesting hypotheses of of' → Unnests nesting hypotheses (.projection owner field of) (.projection owner field of')
  | lambda {domain domain' body made : Term} (key : Int) : Unnests nesting hypotheses domain domain' → Unnests nesting hypotheses (body.read key) made → hypotheses key = some domain' → key ∉ body.frees → key ∉ nesting.scope → Unnests nesting hypotheses (.lambda domain body) (.lambda domain' (made.enclosed key false 0))
  | pi {domain domain' body made : Term} (key : Int) : Unnests nesting hypotheses domain domain' → Unnests nesting hypotheses (body.read key) made → hypotheses key = some domain' → key ∉ body.frees → key ∉ nesting.scope → Unnests nesting hypotheses (.pi domain body) (.pi domain' (made.enclosed key false 0))
  | letIn {type type' value value' body made : Term} (key : Int) : Unnests nesting hypotheses type type' → Unnests nesting hypotheses value value' → Unnests nesting hypotheses (body.read key) made → hypotheses key = some type' → key ∉ body.frees → key ∉ nesting.scope →
      Unnests nesting hypotheses (.letIn type value body) (.letIn type' value' (made.enclosed key false 0))
/-- More types added, whose variables had no type before. -/
def Nesting.Grows (before : Hypotheses) (nesting nesting' : Nesting) : Prop := ∃ more, nesting' = { nesting with added := nesting.added ++ more } ∧ ∀ one ∈ more, before one.1 = none
theorem Nesting.Grows.here {before : Hypotheses} {nesting : Nesting} : nesting.Grows before nesting := ⟨[], by simp, by simp⟩
theorem Nesting.Grows.then {before after : Hypotheses} {nesting nesting' nesting'' : Nesting} (first : nesting.Grows before nesting') (more : Later before after) (next : nesting'.Grows after nesting'') : nesting.Grows before nesting'' := by
  obtain ⟨one, rfl, new⟩ := first
  obtain ⟨other, rfl, new'⟩ := next
  refine ⟨one ++ other, by simp, fun key among => ?_⟩
  rcases List.mem_append.mp among with among | among
  · exact new key among
  · cases is : before key.1 with
    | none => rfl
    | some type => exact absurd ((new' key among).symm.trans (more is)) (by simp)
/-- What a term becomes, it becomes still when types are added. -/
theorem Unnests.later {nesting nesting' : Nesting} {before after : Hypotheses} {term made : Term} (h : Unnests nesting before term made) (grows : nesting.Grows before nesting') (more : Later before after) : Unnests nesting' after term made := by
  obtain ⟨added, rfl, new⟩ := grows
  have outside {key : Int} {type : Term} (known : before key = some type) (no : key ∉ nesting.scope) : key ∉ ({ nesting with added := nesting.added ++ added } : Nesting).scope := by
    simp only [Nesting.scope, Nesting.keys, List.map_append, List.mem_append, not_or] at no ⊢
    refine ⟨no.1, no.2.1, no.2.2, fun is => ?_⟩
    obtain ⟨one, among, rfl⟩ := List.mem_map.mp is
    rw [new one among] at known; cases known
  induction h with
  | same term => exact .same term
  | container rest among => exact .container rest (List.mem_append_left _ among)
  | apply _ _ ih jh => exact .apply ih jh
  | projection owner field _ ih => exact .projection owner field ih
  | lambda key _ _ known apart no ih jh => exact .lambda key ih jh (more known) apart (outside known no)
  | pi key _ _ known apart no ih jh => exact .pi key ih jh (more known) apart (outside known no)
  | letIn key _ _ _ known apart no ih jh kh => exact .letIn key ih jh kh (more known) apart (outside known no)
/-- A case's type, which has them all, made plain under the block's parameters, or as it was. -/
def Restated (nesting : Nesting) (hypotheses : Hypotheses) (type type' : Term) : Prop :=
  type' = type ∨ ∃ made, Unnests nesting hypotheses ((type.under nesting.parameters.length).placed (nesting.parameters.map fun one => .free one.1) 0) made ∧ type' = Term.over false nesting.parameters made ∧ nesting.parameters.length ≤ type.spans
theorem Restated.later {nesting nesting' : Nesting} {before after : Hypotheses} {type type' : Term} (h : Restated nesting before type type') (grows : nesting.Grows before nesting') (more : Later before after) : Restated nesting' after type type' := by
  have := grows
  obtain ⟨added, rfl, -⟩ := grows
  exact h.imp_right fun ⟨made, unnests, is, enough⟩ => ⟨made, unnests.later this more, is, enough⟩
/-- What a declaration of the container's says at its levels and arguments, closed over the block's parameters. -/
def Nesting.at (nesting : Nesting) (levels : List Level) (args : List Term) (declared : Declared) : Term :=
  Term.over false nesting.parameters (((declared.type.given declared.levels levels).under args.length).placed args 0)
/-- A type added for a container: its header is the container's, and so are its cases, made plain once they are read. -/
def Nesting.Copies (world : World) (hypotheses : Hypotheses) (nesting : Nesting) (read : Prop) (container : Term) (type : WrittenType) : Prop :=
  ∃ id levels args block family declared, container = (Term.constant id levels).applied args ∧ world.block id = some block ∧ family ∈ block.families ∧ family.id = id ∧ world.declared id = some declared ∧ type.type = nesting.at levels args declared ∧
    type.cases.length = family.cases.length ∧ ∀ (place : Nat) case written, family.cases[place]? = some case → type.cases[place]? = some written → ∃ made, world.declared case.id = some made ∧ Restated nesting hypotheses (nesting.at levels args made) written ∧ (¬read → written = nesting.at levels args made)
theorem Nesting.Copies.later {nesting nesting' : Nesting} {before after : Hypotheses} {read : Prop} {container : Term} {type : WrittenType} (h : nesting.Copies world before read container type) (grows : nesting.Grows before nesting') (more : Later before after) : nesting'.Copies world after read container type := by
  have grows' := grows
  obtain ⟨added, rfl, -⟩ := grows
  obtain ⟨id, levels, args, block, family, declared, is, known, among, own, declares, header, long, each⟩ := h
  exact ⟨id, levels, args, block, family, declared, is, known, among, own, declares, header, long, fun place case written at_ at_' => let ⟨made, declares, states, raw⟩ := each place case written at_ at_'; ⟨made, declares, states.later grows' more, raw⟩⟩
rests_on Unnests.later
rests_on Nesting.Copies.later
end Language.Kernel
